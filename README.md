# Erdős 1035 · Spanning cubes and edge-disjoint packings

**Yes.** For some absolute $c>0$, every graph on $N=2^n$ vertices with minimum degree greater than $(1-c)N$ contains the $n$-dimensional cube. The labelling is a bijection. Extra edges between labelled vertices are allowed.

**Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer** proved the result and formalized it in Lean. See their [paper](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/paper/Spanning_Hypercubes.pdf), [Lean proof](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/Erdos1035.lean#L6010-L6025), [spanning version](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/Spanning.lean) and [contribution statement](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/AUTHORS.md). They report substantial assistance from OpenAI systems. The authors give $10^{-1001}$ as one numerical witness. [Davis](https://itsdavis.com/solved-conjectures/results/erdos-1035-spanning-hypercube/formalization/) also has a formalization of this method. The build here uses the four authors' source. For an earlier partial result on [Erdős Problem a Day](https://erdosproblemaday.com/problem/1035), see [Liesegang](https://erdosproblemaday.com/submission/dszb8w).

This is a check of the published solution with two elementary packing consequences. I make no priority claim for the theorem or these consequences.

## One spanning cube from each of several hosts

Suppose $G_0,\ldots,G_{k-1}$ are graphs on the same $N=2^n$ vertices. If

$$
\delta(G_i)>(1-c)N+in\qquad (0\le i<k),
$$

we can take a spanning copy of $Q_n$ in each $G_i$ with **no shared edges between any two copies**. The labellings may differ.

At a fixed vertex a cube uses at most $n$ neighbours. In its own labelling, these are obtained by changing one of the $n$ bits. Deleting all previously used edges from $G_i$ costs at most $in$ neighbours at each vertex, even if some of those edges already lie outside $G_i$. The remaining graph meets the original degree bound. Apply the spanning theorem again.

For a single graph put $a=c/2$. Minimum degree greater than $(1-a)N$ suffices for $k$ edge-disjoint spanning cubes whenever $(k-1)n\le aN$. For $n\ge1$ this gives $1+\lfloor aN/n\rfloor$ copies. All order and degree hypotheses in the formal statement are uniform in $n$.

## Checking the statements

- [Review1035.lean](Review1035.lean) gives the packing proofs. `one_change` relates adjacency to a unique changed bit. `expenses_cover` and `used_size` bound the number of neighbours already used. `residual_degree` is the minimum-degree estimate. `successive_hosts` is the induction, and `single_host` takes the same graph at each step. The use of natural subtraction at $k=0$ makes the conclusion an empty packing.
- `catalogue` restates the exact [Formal Conjectures proposition](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/1035.lean). [verify.py](verify.py) compares that proposition and the [cube definition](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Hypercube.lean) with the pinned sources. The catalogue's open proof is never imported.
- From the upstream checkout the build copies just the two Lean proof sources into an empty proof directory. It compiles those files and the review file with the pinned Lean and mathlib. It checks eleven transitive axiom reports, allowing only `propext`, `Classical.choice` and `Quot.sound`. Three changed sources, ten changed Lean types and two damaged axiom reports are rejection tests. The last step runs `leanchecker --fresh -v Review1035` including imports.

Use a new checkout with Git, Python 3.11 or newer and Lean 4.34.1 including Lake and leanchecker. Run the same command as the [public workflow](.github/workflows/verify.yml).

~~~sh
python3 -B -u verify.py
~~~

The script creates `.work/` and requires it to be absent on entry. To check just the sources and statements, run `python3 -B verify.py --sources-only` in a separate clean checkout.

The source of the four authors is fetched from their repository. The catalogue statement in the review file is adapted from Formal Conjectures, copyright 2026 The Formal Conjectures Authors, under the [Apache License 2.0](LICENSE-Apache-2.0).

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
