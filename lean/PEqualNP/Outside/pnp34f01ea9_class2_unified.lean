import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_class2_cover

/-! # Class-ii unified bridge: 9 LI reject rows close the generic branch

The class-ii route replaces the certificate route's `span_top_of_certs`
(the 9 standard basis matrices are exact combinations of reject word
functionals) with the group-cover engine: nine LINEARLY INDEPENDENT group
rows, each the functional of a color-2-rejected word, force the reject span
TOP (OG.Abside.class2_cover_top) — exactly the `hfull` consumed by
`OG.SpanTop.generic_branch_of_span_top`.

Generic wrapper `class2_generic_branch_of_cover`: all instance-specific
content (which nine words, numerically gated LI at the probe seeds —
dl/_h2_class2_state_rescue.py, 25/25, grid rank 9) sits in the hypotheses
`v9`/`hv9`/`hli`; the Lean side is sorry-free.  This mirrors
`generic_branch_of_certs` (whose instance content sat in `E`/`hE`/`hcert`)
at the class-ii altitude.
-/

namespace OG.Abside

open OG.Run OG.Words OG.I1 OG.SpanTop

/-- **class2_generic_branch_of_cover**: if nine linearly independent group
    rows `v9` all lie in the reject set `rejects9 A B x y`, the generic
    branch is contradictory.  Instance content = the choice of `v9` and the
    proof that its rows are (a) reject words and (b) LI — the same shape as
    `generic_branch_of_certs` with certificates swapped for the cover
    engine. -/
theorem class2_generic_branch_of_cover
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (u v u' v' : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (hu2 : B (none, true) = B (none, false) + outerM u' v')
    (hxi : ∑ i, v i * x i ≠ 0)
    (hnu : ∑ i, v' i * y i ≠ 0)
    (v9 : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hv9 : ∀ k, v9 k ∈ (rejects9 A B x y : Set (Fin 3 → Fin 3 → ℚ)))
    (hli : LinearIndependent ℚ v9) : False :=
  generic_branch_of_span_top A B x y P Q H u v u' v' hu hu2 hxi hnu
    (rejects9 A B x y)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := rejects9_hsub A B x y r hr
      exact ⟨w, hw, heq⟩)
    (class2_cover_top (rejects9 A B x y) v9 hv9 hli)

end OG.Abside

#print axioms OG.Abside.class2_generic_branch_of_cover
