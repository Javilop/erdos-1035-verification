import Spanning

-- The catalogue statement at the end is adapted from Formal Conjectures.
-- Copyright 2026 The Formal Conjectures Authors. Apache License 2.0.
-- See LICENSE-Apache-2.0 and README.md. Only its name and proof are new.

/-!
Verification and consequences of the Howe–Huffman–Kohlmeyer–Kruer theorem.
The hosts of consecutive spanning cubes may be different. All earlier cube
edges are forbidden, also when the vertex labellings change.
-/

open Finset
open scoped Classical
noncomputable section
namespace Review1035

abbrev Bits (n : ℕ) := Fin n → Bool

variable {n : ℕ} {V : Type*}

def Touch (e : Bits n ≃ V) (x y : V) :=
  (SimpleGraph.hypercube n).Adj (e.symm x) (e.symm y)

theorem one_change (e : Bits n ≃ V) (x y : V) :
    Touch e x y ↔ ∃! i : Fin n, e.symm x i ≠ e.symm y i := by
  rw [Touch, SimpleGraph.hypercube_adj, card_eq_one_iff_existsUnique]
  simp only [mem_filter, mem_univ, true_and]

def expenses (e : Bits n ≃ V) (x : V) : Finset V :=
  univ.image fun i : Fin n => e (Function.update (e.symm x) i (!(e.symm x i)))

theorem expenses_size (e : Bits n ≃ V) (x : V) : (expenses e x).card ≤ n := by
  exact card_image_le.trans (by simp)

theorem expenses_cover {e : Bits n ≃ V} {x y : V} (h : Touch e x y) :
    y ∈ expenses e x := by
  obtain ⟨i,hi,hu⟩ := (one_change e x y).mp h
  refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
  apply e.symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    cases a : e.symm x i <;> cases b : e.symm y i <;> simp_all
  · rw [Function.update_of_ne hj]
    by_contra hn
    exact hj (hu j hn)

def used (L : ℕ → Bits n ≃ V) (k : ℕ) (x : V) : Finset V :=
  (range k).biUnion fun i => expenses (L i) x

theorem used_size (L : ℕ → Bits n ≃ V) (k : ℕ) (x : V) :
    (used L k x).card ≤ k*n := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ range k, n := sum_le_sum fun i _ => expenses_size (L i) x
    _ = _ := by simp

def residual (G : SimpleGraph V) (L : ℕ → Bits n ≃ V) (k : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ∀ i < k, ¬ Touch (L i) x y
  symm.symm _ _ h := ⟨h.1.symm, fun i h' z => h.2 i h' (SimpleGraph.Adj.symm z)⟩
  loopless.irrefl x h := G.loopless.irrefl x h.1

variable [Fintype V]

theorem residual_degree (G : SimpleGraph V) (L : ℕ → Bits n ≃ V) (k : ℕ) (x : V) :
    #{y | G.Adj x y} ≤ #{y | (residual G L k).Adj x y} + k*n := by
  have hs : (univ.filter fun y => G.Adj x y) ⊆ (univ.filter fun y => (residual G L k).Adj x y) ∪ used L k x := by
    intro y hy
    by_cases hr : ∀ i < k, ¬ Touch (L i) x y
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2, hr⟩)
    push Not at hr
    obtain ⟨i,hi,h⟩ := hr
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr hi, expenses_cover h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (used_size L k x) _))

/-- Graph i pays n edges at each vertex per previously embedded cube.
The degree requirement applies separately to the host at each step. -/
theorem successive_hosts :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
      Fintype.card V = 2 ^ n → ∀ G : ℕ → SimpleGraph V, ∀ k : ℕ,
      (∀ i < k, ∀ x, (#{y | (G i).Adj x y} : ℝ) >
        (1 - c) * 2 ^ n + ((i*n:ℕ) : ℝ)) →
      ∃ L : ℕ → Bits n ≃ V,
        (∀ i < k, ∀ x y, Touch (L i) x y → (G i).Adj x y) ∧
        ∀ i < k, ∀ j < i, ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y := by
  obtain ⟨c, hc, h⟩ := Audit1035.spanning
  refine ⟨c,hc,?_⟩
  intro n V _ hv G k
  induction k with
  | zero =>
    intro _
    have eq : Fintype.card (Bits n) = Fintype.card V := by simp [hv, Bits]
    exact ⟨fun _ => Fintype.equivOfCardEq eq, by simp⟩
  | succ k ih =>
    intro hg
    obtain ⟨L, embeds, sep⟩ := ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))
    have enough : ∀ x, (#{y | (residual (G k) L k).Adj x y} : ℝ) > (1-c) * 2^n := by
      intro x
      have degree := residual_degree (G k) L k x
      have cast := (Nat.cast_le (α := ℝ)).mpr degree
      rw [Nat.cast_add] at cast
      exact lt_of_add_lt_add_right ((hg k (Nat.lt_succ_self k) x).trans_le cast)
    obtain ⟨e,he⟩ := h n V hv _ enough
    have sound : ∀ x y, Touch e x y → (residual (G k) L k).Adj x y := by
      intro x y hexy
      simpa only [Equiv.apply_symm_apply] using he _ _ ((one_change e x y).mp hexy)
    refine ⟨Function.update L k e, ?_, ?_⟩
    · intro i hi x y hadj
      by_cases hik : i = k
      · subst i
        rw [Function.update_self] at hadj
        exact (sound x y hadj).1
      · rw [Function.update_of_ne hik] at hadj
        exact embeds i (by omega) x y hadj
    · intro i hi j hj x y hadj
      rw [Function.update_of_ne (show j ≠ k by omega)]
      by_cases hik : i = k
      · subst i
        rw [Function.update_self] at hadj
        exact (sound x y hadj).2 j hj
      · rw [Function.update_of_ne hik] at hadj
        exact sep i (by omega) j hj x y hadj

/-- For one dense host this gives an edge-disjoint packing on a linear
fraction of the available degree. For k=1 this is the spanning statement. -/
theorem single_host :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
      Fintype.card V = 2 ^ n → ∀ G : SimpleGraph V, ∀ k : ℕ,
      (∀ x, (#{y | G.Adj x y} : ℝ) > (1 - c) * 2 ^ n) →
      ((((k-1)*n:ℕ) : ℝ) ≤ c * 2 ^ n) →
      ∃ L : Fin k → Bits n ≃ V,
        (∀ i x y, (∃! j : Fin n, (L i).symm x j ≠ (L i).symm y j) → G.Adj x y) ∧
        ∀ i j, i ≠ j → ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y := by
  obtain ⟨c, hc, h⟩ := successive_hosts
  refine ⟨c/2, by positivity, ?_⟩
  intro n V _ hv G k hG hk
  have enough : ∀ i < k, ∀ x, (#{y | G.Adj x y} : ℝ) >
      (1-c) * 2^n + ((i*n:ℕ) : ℝ) := by
    intro i hi x
    have le : ((i*n:ℕ) : ℝ) ≤ (((k-1)*n:ℕ) : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_right n (by omega))
    nlinarith only [le, hk, hG x]
  obtain ⟨L, embeds, sep⟩ := h n V hv (fun _ => G) k enough
  refine ⟨fun i => L i, ?_, ?_⟩
  · intro i x y adj
    exact embeds i i.isLt x y ((one_change _ _ _).mpr adj)
  · intro i j hij x y hix hjx
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact sep j j.isLt i hlt x y hjx hix
    · exact sep i i.isLt j hgt x y hix hjx

theorem catalogue :
    ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G :=
  Erdos1035.erdos_1035

/- Statement checks. The matching types must still elaborate outside of fail_if_success. -/
example : ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
        (SimpleGraph.hypercube n).IsContained G := by
  let _target : Prop := ∃ c > 1, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
           (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
             (SimpleGraph.hypercube n).IsContained G
  fail_if_success
    have _changed : _target := catalogue
  let _target : Prop := ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
           (∀ v, (G.degree v : ℝ) ≥ (1 - c) * 2 ^ n) →
             (SimpleGraph.hypercube n).IsContained G
  fail_if_success
    have _changed : _target := catalogue
  let _target : Prop := ∃ c > 0, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
           (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
             ¬ (SimpleGraph.hypercube n).IsContained G
  fail_if_success
    have _changed : _target := catalogue
  exact catalogue

example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
      Fintype.card V = 2 ^ n → ∀ G : ℕ → SimpleGraph V, ∀ k : ℕ,
      (∀ i < k, ∀ x, (#{y | (G i).Adj x y} : ℝ) >
        (1 - c) * 2 ^ n + ((i*n:ℕ) : ℝ)) →
      ∃ L : ℕ → Bits n ≃ V,
        (∀ i < k, ∀ x y, Touch (L i) x y → (G i).Adj x y) ∧
        ∀ i < k, ∀ j < i, ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y := by
  let _target : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
           Fintype.card V = 2 ^ n → ∀ G : ℕ → SimpleGraph V, ∀ k : ℕ,
           (∀ i < k, ∀ x, (#{y | (G i).Adj x y} : ℝ) >
             (1 - c) * 2 ^ n + ((i:ℕ) : ℝ)) →
           ∃ L : ℕ → Bits n ≃ V,
             (∀ i < k, ∀ x y, Touch (L i) x y → (G i).Adj x y) ∧
             ∀ i < k, ∀ j < i, ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y
  fail_if_success
    have _changed : _target := successive_hosts
  let _target : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
           Fintype.card V = 2 ^ n → ∀ G : ℕ → SimpleGraph V, ∀ k : ℕ,
           (∀ i < k, ∀ x, (#{y | (G i).Adj x y} : ℝ) >
             (1 - c) * 2 ^ n + ((i*n:ℕ) : ℝ)) →
           ∃ L : ℕ → Bits n ≃ V,
             (∀ i < k, ∀ x y, Touch (L i) x y → (G i).Adj x y) ∧
             ∀ i < k, ∀ j < k, ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y
  fail_if_success
    have _changed : _target := successive_hosts
  let _target : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
           Fintype.card V = 2 ^ n → ∀ G : ℕ → SimpleGraph V, ∀ k : ℕ,
           (∀ i < k, ∀ x, (#{y | (G i).Adj x y} : ℝ) >
             (1 - c) * 2 ^ n + ((i*n:ℕ) : ℝ)) →
           ∃ L : ℕ → Bits n ≃ V,
             (∀ i < k, ∀ x y, Touch (L i) x y → (G k).Adj x y) ∧
             ∀ i < k, ∀ j < i, ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y
  fail_if_success
    have _changed : _target := successive_hosts
  exact successive_hosts

example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
      Fintype.card V = 2 ^ n → ∀ G : SimpleGraph V, ∀ k : ℕ,
      (∀ x, (#{y | G.Adj x y} : ℝ) > (1 - c) * 2 ^ n) →
      ((((k-1)*n:ℕ) : ℝ) ≤ c * 2 ^ n) →
      ∃ L : Fin k → Bits n ≃ V,
        (∀ i x y, (∃! j : Fin n, (L i).symm x j ≠ (L i).symm y j) → G.Adj x y) ∧
        ∀ i j, i ≠ j → ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y := by
  let _target : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
           Fintype.card V = 2 ^ n → ∀ G : SimpleGraph V, ∀ k : ℕ,
           (∀ x, (#{y | G.Adj x y} : ℝ) > (1 - c) * 2 ^ n) →
           ((((k-1)*(n-1):ℕ) : ℝ) ≤ c * 2 ^ n) →
           ∃ L : Fin k → Bits n ≃ V,
             (∀ i x y, (∃! j : Fin n, (L i).symm x j ≠ (L i).symm y j) → G.Adj x y) ∧
             ∀ i j, i ≠ j → ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y
  fail_if_success
    have _changed : _target := single_host
  let _target : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
           Fintype.card V = 2 ^ n → ∀ G : SimpleGraph V, ∀ k : ℕ,
           (∀ x, (#{y | G.Adj x y} : ℝ) > (1 - c) * 2 ^ n) →
           ((((k-1)*n:ℕ) : ℝ) ≤ c * 2 ^ n) →
           ∃ L : Fin k → Bits n ≃ V,
             (∀ i x y, (∃ j : Fin n, (L i).symm x j ≠ (L i).symm y j) → G.Adj x y) ∧
             ∀ i j, i ≠ j → ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y
  fail_if_success
    have _changed : _target := single_host
  let _target : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
           Fintype.card V = 2 ^ n → ∀ G : SimpleGraph V, ∀ k : ℕ,
           (∀ x, (#{y | G.Adj x y} : ℝ) > (1 - c) * 2 ^ n) →
           ((((k-1)*n:ℕ) : ℝ) ≤ c * 2 ^ n) →
           ∃ L : Fin k → Bits n ≃ V,
             (∀ i x y, (∃! j : Fin n, (L i).symm x j ≠ (L i).symm y j) → G.Adj x y) ∧
             ∀ i j, i = j → ∀ x y, Touch (L i) x y → ¬ Touch (L j) x y
  fail_if_success
    have _changed : _target := single_host
  let _target : Prop := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ V : Type*, ∀ [Fintype V],
           Fintype.card V = 2 ^ n → ∀ G : SimpleGraph V, ∀ k : ℕ,
           (∀ x, (#{y | G.Adj x y} : ℝ) > (1 - c) * 2 ^ n) →
           ((((k-1)*n:ℕ) : ℝ) ≤ c * 2 ^ n) →
           ∃ L : Fin k → Bits n ≃ V,
             (∀ i x y, (∃! j : Fin n, (L i).symm x j ≠ (L i).symm y j) → G.Adj x y) ∧
             ∀ i j, i ≠ j → ∀ x y, Touch (L i) x y → Touch (L j) x y
  fail_if_success
    have _changed : _target := single_host
  exact single_host

end Review1035
#print axioms Erdos1035.erdos_1035
#print axioms Erdos1035.erdos_1035_manuscript
#print axioms Audit1035.spanning
#print axioms Review1035.one_change
#print axioms Review1035.expenses_size
#print axioms Review1035.expenses_cover
#print axioms Review1035.used_size
#print axioms Review1035.residual_degree
#print axioms Review1035.successive_hosts
#print axioms Review1035.single_host
#print axioms Review1035.catalogue
