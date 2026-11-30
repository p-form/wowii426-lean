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
# Challenge: WOWII Conjecture 426

Conjecture 426 of E. DeLaViña's *Written on the Wall II* (announced Dec. 8, 2010) states: let `G`
be a connected graph on `n > 3` vertices and `M` the set of vertices of maximum degree. Then
`i(G) ≤ n - γ(G[N(M)])`, where `i(G)` is the independent domination number, `γ` the domination
number and `N(M)` the set of vertices adjacent to at least one vertex of `M` (it may meet `M`).

`IsDominating`, `IsNDominatingSet`, `dominationNumber`, `IsNIndepDominatingSet` and
`indepDominationNumber` are copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean` (The Formal Conjectures
Authors, Apache-2.0), and `setNeighborhood` from
`FormalConjectures/WrittenOnTheWallII/GraphConjecture430a.lean`. The `sorry` marks the statement
to be proved; it is not a proof.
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

/--
WOWII [Conjecture 426](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
(announced Dec. 8, 2010): let `G` be a connected graph on `n > 3` vertices and `M` the vertices of
maximum degree. Then `i(G) ≤ n - γ(G[N(M)])`, where `i` is the independent domination number,
`γ` the domination number and `N(M)` the set of vertices adjacent to a vertex of `M`.
-/
theorem conjecture426 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    (G.indepDominationNumber : ℤ) ≤ Fintype.card α -
      (G.induce (setNeighborhood G (maxDegreeVertices G) : Set α)).dominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture426
