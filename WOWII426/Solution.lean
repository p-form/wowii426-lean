/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Daniel Huang.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Solution: a proof of WOWII Conjecture 426

The statement and the definitions it uses are copied verbatim from `Challenge.lean`.

Proof. The bound holds for every vertex set `M`, not only the vertices of maximum degree, and
needs neither connectivity nor `n > 3`. Let `J` be a maximal independent subset of `M` and `I` a
maximal independent set of `G` containing `J`; then `I` is an independent dominating set, so
`i(G) ≤ |I|`. We claim `S = N(M) \ I` dominates `G[N(M)]`. A vertex of `N(M)` outside `I` lies
in `S`. A vertex `x ∈ N(M) ∩ I` has a neighbour `m ∈ M`; then `m ∉ I` because `I` is independent,
so `m ∉ J`, and by the maximality of `J` the vertex `m` has a neighbour in `J ⊆ M`. Hence
`m ∈ N(M) \ I = S`, and `x` is dominated by `m` in `G[N(M)]`. So
`γ(G[N(M)]) ≤ |S| ≤ n - |I| ≤ n - i(G)`.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture426

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- DeLaViña's `N(S)`: the union of open vertex neighborhoods. This may
intersect `S`. -/
def setNeighborhood (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Finset α :=
  Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v

/-- The set `M` of vertices of maximum degree. -/
def maxDegreeVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter fun v => G.degree v = G.maxDegree

end WrittenOnTheWallII.GraphConjecture426

namespace WOWII426

open SimpleGraph Finset WrittenOnTheWallII.GraphConjecture426

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

omit [Fintype α] [DecidableRel G.Adj] in
/-- If `a` has no neighbour in `s` and `s` is independent, then `insert a s` is independent. -/
theorem indep_insert {s : Finset α} {a : α} (hs : G.IsIndepSet (s : Set α))
    (ha : ∀ b ∈ s, ¬ G.Adj a b) : G.IsIndepSet (insert a s : Finset α) := by
  rw [coe_insert]
  refine Set.pairwise_insert.mpr ⟨hs, fun b hb _ => ⟨ha b hb, fun h' => ha b hb h'.symm⟩⟩

omit [Fintype α] in
/-- Every `S ⊆ T` with `S` independent extends to an independent `I` with `S ⊆ I ⊆ T` such that
every vertex of `T` outside `I` has a neighbour in `I`. -/
theorem exists_maximal_indep (T S : Finset α) (hST : S ⊆ T) (hS : G.IsIndepSet (S : Set α)) :
    ∃ I : Finset α, S ⊆ I ∧ I ⊆ T ∧ G.IsIndepSet (I : Set α) ∧
      ∀ v ∈ T, v ∉ I → ∃ u ∈ I, G.Adj v u := by
  classical
  let F := T.powerset.filter fun I => S ⊆ I ∧ G.IsIndepSet (I : Set α)
  have hF : S ∈ F := by simp [F, hST, hS]
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image Finset.card ⟨S, hF⟩
  simp only [F, mem_filter, mem_powerset] at hI
  obtain ⟨hIT, hSI, hIind⟩ := hI
  refine ⟨I, hSI, hIT, hIind, fun v hvT hvI => ?_⟩
  by_contra hno
  push Not at hno
  have hins : insert v I ∈ F := by
    simp only [F, mem_filter, mem_powerset]
    exact ⟨insert_subset hvT hIT, hSI.trans (subset_insert v I), indep_insert G hIind hno⟩
  have := hmax _ hins
  rw [card_insert_of_notMem hvI] at this
  omega

/-- The general bound: for every set `M` of vertices, `i(G) + γ(G[N(M)]) ≤ n`. -/
theorem main (M : Finset α) :
    G.indepDominationNumber +
      (G.induce (setNeighborhood G M : Set α)).dominationNumber ≤ Fintype.card α := by
  classical
  set NM := setNeighborhood G M with hNM
  -- `J`: a maximal independent subset of `M`; `I`: a maximal independent set of `G` containing `J`.
  obtain ⟨J, -, hJM, hJind, hJmax⟩ :=
    exists_maximal_indep G M ∅ (empty_subset _) (by simp)
  obtain ⟨I, hJI, -, hIind, hImax⟩ :=
    exists_maximal_indep G univ J (subset_univ _) hJind
  -- `I` is an independent dominating set.
  have hIdom : G.IsDominating (I : Set α) := by
    intro v
    by_cases hv : v ∈ I
    · exact Or.inl hv
    · obtain ⟨u, hu, huv⟩ := hImax v (mem_univ v) hv
      exact Or.inr ⟨u, hu, huv⟩
  have hi : G.indepDominationNumber ≤ I.card :=
    Nat.sInf_le ⟨I, ⟨hIind, hIdom, rfl⟩⟩
  -- Key step: every vertex of `N(M) ∩ I` has a neighbour in `N(M) \ I`.
  have key : ∀ x ∈ NM, x ∈ I → ∃ m ∈ NM, m ∉ I ∧ G.Adj x m := by
    intro x hx hxI
    simp only [hNM, setNeighborhood, mem_filter, mem_univ, true_and] at hx
    obtain ⟨m, hmM, hmx⟩ := hx
    have hmI : m ∉ I := fun hmI => hIind hmI hxI hmx.ne hmx
    have hmJ : m ∉ J := fun h => hmI (hJI h)
    obtain ⟨j, hjJ, hmj⟩ := hJmax m hmM hmJ
    refine ⟨m, ?_, hmI, hmx.symm⟩
    simp only [hNM, setNeighborhood, mem_filter, mem_univ, true_and]
    exact ⟨j, hJM hjJ, hmj.symm⟩
  -- `S = N(M) \ I` dominates `G[N(M)]`.
  let S : Finset (NM : Set α) := univ.filter fun y => y.1 ∉ I
  have hSdom : (G.induce (NM : Set α)).IsDominating (S : Set (NM : Set α)) := by
    intro y
    by_cases hy : y.1 ∈ I
    · obtain ⟨m, hmNM, hmI, hym⟩ := key y.1 y.2 hy
      refine Or.inr ⟨⟨m, hmNM⟩, ?_, ?_⟩
      · simp [S, hmI]
      · simpa using hym
    · exact Or.inl (by simp [S, hy])
  have hg : (G.induce (NM : Set α)).dominationNumber ≤ S.card :=
    Nat.sInf_le ⟨S, ⟨hSdom, rfl⟩⟩
  -- `|S| ≤ |V \ I| = n - |I|`.
  have hS : S.card ≤ Iᶜ.card := by
    rw [← card_map (Function.Embedding.subtype _)]
    apply card_le_card
    intro x hx
    simp only [S, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  have hc := card_add_card_compl I
  omega

/-- WOWII Conjecture 426, as the case `M = maxDegreeVertices G` of `main`. -/
theorem conjecture426' (G : SimpleGraph α) [DecidableRel G.Adj] :
    (G.indepDominationNumber : ℤ) ≤ Fintype.card α -
      (G.induce (setNeighborhood G (maxDegreeVertices G) : Set α)).dominationNumber := by
  have := main G (maxDegreeVertices G)
  omega

end WOWII426

namespace WrittenOnTheWallII.GraphConjecture426

variable {α : Type*} [Fintype α] [DecidableEq α]

-- `h` and `hn` are part of the stated conjecture; the proof does not need them.
set_option linter.unusedVariables false in
/--
WOWII [Conjecture 426](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
(announced Dec. 8, 2010): let `G` be a connected graph on `n > 3` vertices and `M` the vertices of
maximum degree. Then `i(G) ≤ n - γ(G[N(M)])`, where `i` is the independent domination number,
`γ` the domination number and `N(M)` the set of vertices adjacent to a vertex of `M`.
-/
theorem conjecture426 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    (G.indepDominationNumber : ℤ) ≤ Fintype.card α -
      (G.induce (setNeighborhood G (maxDegreeVertices G) : Set α)).dominationNumber :=
  WOWII426.conjecture426' G

end WrittenOnTheWallII.GraphConjecture426
