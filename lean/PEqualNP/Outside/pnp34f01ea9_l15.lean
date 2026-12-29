import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l13
import PEqualNP.Outside.pnp34f01ea9_generic_orbit

/-! # L15: generic rejects9 membership for the single-letter words

At the generic fit-instance pair (l12 AmatG/BmatG) the three single-letter
word functionals [NF], [0F], [1F] sit in the rejects9 carrier set by
construction (each is the corresponding insert head).  Membership of the
whole 9-word family in span(rejects11) then needs only the subset chain;
the two-letter words ride the l10/l13 decompositions.  This is the
word-side foundation the per-instance det-certificate route consumes.
0-sorry. -/

namespace OG.LayeredL15

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GenericOrbit OG.LayeredL12

variable (ANF BNF : Fin 3 → Fin 3 → ℚ)
  (u v a0 b0 a1 b1 x : Fin 3 → ℚ) (up vp c0 d0 c1 d1 y : Fin 3 → ℚ)

/-- [NF] functional is in rejects9 by construction (carrier head). -/
theorem NF_mem_rejects9 :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false)]
      ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y := by
  classical
  unfold rejects9
  exact Finset.mem_insert_self _ _

/-- [0F] functional is in rejects9 by construction. -/
theorem F0_mem_rejects9 :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y ([(some 0, false)] : List L)
      ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y := by
  classical
  show c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)]
    ∈ insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [NF]) (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)]) _)
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- [1F] functional is in rejects9 by construction. -/
theorem F1_mem_rejects9 :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y ([(some 1, false)] : List L)
      ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y := by
  classical
  show c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 1, false)]
    ∈ insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [NF]) (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)])
      (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 1, false)]) _))
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

end OG.LayeredL15
