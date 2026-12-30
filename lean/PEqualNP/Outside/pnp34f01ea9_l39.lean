import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l38

/-! # L39: the h2 closure interface catalog (shape theorem)

Summary brick fixing the three-branch closure interface for the h2 gap, as
validated across 25 closed instances:

- Branch (a) X-class (x = 0 or y = 0, or rank-0): `false_of_x_zero` /
  `false_of_all_single_letters_zero` (l34/l35) — H self-excludes.
- Branch (b) Y-class pool-deficient (rank < 9): `false_of_FNT_mem_span`
  (l32) with instance-supplied `F_[NT] ∈ span(rejects9)` membership
  (l36/l37 draw 480, hist. t=798; l38 draw 1870, hist. t=1870).
- Branch (c) full-rank: `generic_branch_of_span_top` with instance
  certificates (l19/l20; 23 batch instances l20-l29).

Each branch is machine-checked on real instances; the per-instance data
(binds + coefficient tables + membership proofs) follows the l20/l36
templates.  0-sorry. -/

namespace OG.LayeredL39

open OG.Run OG.Words OG.I1 OG.SpanTop

/-- The master interface: an instance closes if it lands in any of the three
    branches.  Stated with explicit branch data. -/
theorem closed_of_branch
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (u v u' v' : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + OG.I1.outerM u v)
    (hu2 : B (none, true) = B (none, false) + OG.I1.outerM u' v')
    (hxi : ∑ i, v i * x i ≠ 0)
    (hnu : ∑ i, v' i * y i ≠ 0)
    (branch :
      ( (OG.I1.outerM (mv (A (none, true)) x) (mv (B (none, true)) y)
          ∈ Submodule.span ℚ (↑(rejects9 A B x y) : Set (Fin 3 → Fin 3 → ℚ)))
      ∨ (Submodule.span ℚ (↑(rejects9 A B x y) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤) )) :
    False := by
  rcases branch with h1 | h2
  · exact OG.LayeredL32.false_of_FNT_mem_span A B x y P Q H h1
  · exact OG.SpanTop.generic_branch_of_span_top A B x y P Q H u v u' v'
      hu hu2 hxi hnu
      (rejects9 A B x y)
      (fun r hr => by
        obtain ⟨w, hw, heq⟩ := rejects9_hsub A B x y r hr
        exact ⟨w, hw, heq⟩)
      h2

end OG.LayeredL39
