# Written on the Wall II, Conjecture 426

A Lean 4 proof of Graffiti.pc Conjecture 426 from Written on the Wall II
(https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/).

Let `G` be a connected graph on `n > 3` vertices and `M` the vertices of maximum degree. Then
`i(G) ≤ n - γ(G[N(M)])`, where `i(G)` is the independent domination number, `γ` the domination
number and `N(M)` the set of vertices adjacent to a vertex of `M`.

The proof gives `i(G) + γ(G[N(M)]) ≤ n` for every graph `G` and every vertex set `M`. Take a
maximal independent subset `J` of `M` and a maximal independent set `I ⊇ J`; then `N(M) \ I`
dominates `G[N(M)]`.

Palomar verified the Lean proof in [registry entry PALOMAR-2026-12-03-000004 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000004&version=1).

The `WOWII426/` package contains the files used for verification:

- `WOWII426/Challenge.lean` states the conjecture, with `sorry`, in the form proposed for the
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) file
  `FormalConjectures/WrittenOnTheWallII/GraphConjecture426.lean`. The domination definitions are
  copied from that repository, so the package depends only on Mathlib.
- `WOWII426/Solution.lean` repeats those declarations and proves the statement, through the general
  theorem `WOWII426.main`.
- `WOWII426/comparator.json` and `WOWII426/formalization.yaml` are the Palomar comparator
  configuration and metadata.

Build (Lean 4.35.0, Mathlib `ccbef15`):

    lake exe cache get
    lake build

The main theorem is `WrittenOnTheWallII.GraphConjecture426.conjecture426`. It uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

The paper is [`wowii426.pdf`](wowii426.pdf): D. Huang, *Independent domination and the
neighbourhood of the maximum-degree vertices: Graffiti.pc Conjecture 426*, 2026.
`verify426.c` checks the inequality on graphs in graph6 format, for example all connected graphs
on 9 vertices from nauty's `geng`.

Formal Conjectures: issue #8720 and PR #8721 in google-deepmind/formal-conjectures.

Author: Daniel Huang.
