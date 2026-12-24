#!/usr/bin/env python3
"""Check a pinned proof, its catalogue target, and the independent review."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import time
from urllib.request import Request, urlopen



ROOT = Path(__file__).resolve().parent
PROJECT = json.loads((ROOT / "project.json").read_bytes())
N = PROJECT["number"]
REVIEW = f"Review{N}"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run(cwd, *args, capture=False):
    return sp.run(args, cwd=cwd, check=True, text=True,
                  stdout=sp.PIPE if capture else None).stdout


def git(cwd, *args):
    return run(cwd, "git", "--no-optional-locks", "-c", "pack.threads=1",
               "-c", "index.threads=1", *args, capture=True).strip()


def retry(action):
    for attempt in range(3):
        try:
            return action()
        except (sp.CalledProcessError, OSError):
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


def checkout(path, url, revision, folder=""):
    path.mkdir(parents=True, exist_ok=True)
    require(url.startswith("https://github.com/") and re.fullmatch("[0-9a-f]{40}", revision),
            "Only pinned public GitHub sources are expected")
    git(path, "init", "-q")
    git(path, "remote", "add", "origin", url)
    if folder:
        git(path, "sparse-checkout", "init", "--no-cone" if folder[0] == "/*" else "--cone")
        git(path, "sparse-checkout", "set", *folder)
    retry(lambda: git(path, "fetch", "-q", "--depth=1", "--no-tags",
                      *(["--filter=blob:none"] if folder else []), "origin", revision))
    retry(lambda: git(path, "checkout", "-q", "--detach", revision))
    require(git(path, "rev-parse", "HEAD") == revision, f"Revision mismatch in {path.name}")
    require(not git(path, "status", "--porcelain"), f"Dirty checkout: {path.name}")
    print("Verified", path.name, revision)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def screen(text, name):
    # This additional check does not replace the kernel checks below.
    code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
    forbidden = r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|run_cmd)\b"
    require(not re.search(forbidden, code), f"Unexpected token in {name}")
    require(not re.search(r"\bimport\s+Question\b", code), "Statement-only import")


def download(url, expected):
    def fetch():
        with urlopen(Request(url, headers={"User-Agent": "Lean-source-review"}), timeout=80) as r:
            return r.read()
    data = retry(fetch)
    require(digest(data) == expected, f"Source mismatch at {url}")
    return data


def check_pins(repo):
    files = {}
    for row in (ROOT / "sources.sha256").read_text().splitlines():
        h, name = row.split("  ", 1)
        p = repo / name
        require(not p.is_symlink() and p.resolve().is_relative_to(repo) and name not in files,
                "Invalid source path")
        require(digest(p.read_bytes()) == h, f"Source mismatch {name}")
        files[name] = h
    return files


def reports(text, expected):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    require([name for name, _ in rows] == expected and len(set(expected)) == len(expected),
            "Missing, duplicate or unexpected axiom report")
    for name, value in rows:
        actual = {v.strip() for v in value.split(",")} if value else set()
        require(actual <= STANDARD, f"Unexpected dependency for {name}: {actual}")


def signatures(body, name):
    return body.split("theorem " + name + " :", 1)[1].split(" :=", 1)[0].strip()


def compare(text, model, fc, review):
    block = lambda x: x.split("namespace SimpleGraph", 1)[1].split("end SimpleGraph", 1)[0]
    require(block(text) == block(model), "Hypercube definition mismatch")
    target = signatures(fc, "erdos_1035")
    require(signatures(text, "erdos_1035") == target, "Upstream target mismatch")
    require(signatures(review, "catalogue") == target, "Review target mismatch")


def prepare(repo):
    checkout(repo, "https://github.com/" + PROJECT["repo"], PROJECT["commit"])
    require(set(check_pins(repo)) == {"lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                     "Spanning.lean", "Erdos1035.lean"}, "Incomplete manifest")
    require((repo / "lean-toolchain").read_text() == (ROOT / "lean-toolchain").read_text(),
            "Toolchain mismatch")
    require(not list(repo.rglob("*.olean")), "Found a prebuilt module")
    source = (repo / "Erdos1035.lean").read_text()
    spanning = (repo / "Spanning.lean").read_text()
    review = (ROOT / "Review1035.lean").read_text()
    for name, body in [("Main theorem", source), ("Spanning", spanning), ("Review", review)]:
        screen(body, name)
    require(spanning.startswith("import Erdos1035\n") and review.startswith("import Spanning\n"),
            "Unexpected import chain")
    require(review.count("  fail_if_success\n    have _changed : _target") == PROJECT["controls"] ==
            review.count("  let _target : Prop") == 10, "Control count")
    require(re.findall(r"^#print axioms ([\w.]+)$", review, re.M) == PROJECT["reports"],
            "Unexpected axiom declarations")
    base = "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/"
    data = {n: download(base + PROJECT["fc_commit"] + "/" + n, h).decode()
            for n, h in PROJECT["catalogue"].items()}
    model = data["FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean"]
    fc = data["FormalConjectures/ErdosProblems/1035.lean"]
    compare(source, model, fc, review)
    for index, changed in enumerate([
        source.replace("u i ≠ v i", "u i = v i", 1),
        source.replace("> (1 - c) * 2 ^ n", "≥ (1 - c) * 2 ^ n"),
        source.replace("theorem erdos_1035 :\n    ∃ c > 0", "theorem erdos_1035 :\n    ∃ c > 1")
    ]):
        try:
            compare(changed, model, fc, review)
        except RuntimeError:
            continue
        raise RuntimeError(f"Missed altered source {index}")
    print("PASS five pinned files, exact cube definition, catalogue statement and 3 controls.")
    return sorted(set(re.findall(r"^import (Mathlib\.\S+)$", source, re.M)))


def libraries(work, repo, modules):
    dependencies = json.loads((repo / "lake-manifest.json").read_bytes())["packages"]
    pins = {d["name"]: d for d in dependencies}
    require(len(pins) == 9 and pins["mathlib"]["rev"] == PROJECT["mathlib"], "Unexpected lockfile")
    math = work / "mathlib"
    checkout(math, pins["mathlib"]["url"], PROJECT["mathlib"])
    folders = [math]
    for lib in json.loads((math / "lake-manifest.json").read_bytes())["packages"]:
        name = lib["name"]
        require(re.fullmatch(r"\w+", name) and pins[name]["rev"] == lib["rev"], name)
        dest = math / ".lake/packages" / name
        checkout(dest, lib["url"], lib["rev"])
        folders.append(dest)
    require(len(folders) == 9 and len(modules) >= 20, "Incomplete import set")
    cache = work / "cache"
    os.environ["MATHLIB_CACHE_DIR"] = str(cache)
    retry(lambda: run(math, "lake", "exe", "cache", "get", *modules))
    for folder in folders:
        require(not git(folder, "status", "--porcelain", "--untracked-files=no"), "Edited dependency")
    return [p / ".lake/build/lib/lean" for p in folders]


def prove(folder, repo, libs):
    folder.mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [folder, *libs]))
    for name in ["Erdos1035", "Spanning", REVIEW]:
        source = (ROOT if name == REVIEW else repo) / (name + ".lean")
        shutil.copyfile(source, folder / source.name)
        flags = ["-DwarningAsError=true"] if name == REVIEW else []
        run_result = sp.run(["lean", "-j1", *flags, "-Dformat.width=1000000", "-o",
                             name + ".olean", source.name], cwd=folder, text=True,
                            stdout=sp.PIPE, stderr=sp.STDOUT)
        print(run_result.stdout)
        require(run_result.returncode == 0, "Compilation failed in " + name)
        print("PASS source compilation", name)
    text = run_result.stdout
    reports(text, PROJECT["reports"])
    for bad in ["", text.replace("propext", "sorryAx", 1)]:
        try:
            reports(bad, PROJECT["reports"])
        except RuntimeError:
            continue
        raise RuntimeError("Bad axiom report accepted")
    print("PASS eleven axiom reports, two negative report checks and ten type controls")
    run(folder, "leanchecker", "--fresh", "-v", REVIEW)
    print("PASS fresh kernel replay including all imports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="compare texts without running Lean")
    args = parser.parse_args()
    work = ROOT / ".work"
    work.mkdir()
    os.environ.pop("LEAN_PATH", None)
    os.environ.update(LEAN_NUM_THREADS="1", MATHLIB_NO_CACHE_ON_UPDATE="1", OMP_NUM_THREADS="1")
    repo = work / "upstream"
    modules = prepare(repo)
    if args.sources_only:
        print("Source checks only. Lean has not been run.")
        return
    version = run(ROOT, "lean", "--version", capture=True)
    require(PROJECT["lean_commit"] in version and "version 4.34.1," in version, "Lean version")
    print(version)
    prove(work / "proof", repo, libraries(work, repo, modules))


if __name__ == "__main__":
    main()
