import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l15
import PEqualNP.Outside.pnp34f01ea9_generic_orbit

/-! # L16: generic two-letter rejects9 membership ([NF, 2F] and [NF, 2T])

rejects9's insert chain order (spantop.lean):
  head [NF], then 0F, 1F, [NF,2F], [NF,2T], [NF,1F], [NF,1T], [NF,0F], [NF,0T].
l15 covered the first three.  This brick covers the next two two-letter words
at the generic AmatG/BmatG pair via the same show-with-insert-chain route.
0-sorry. -/

namespace OG.LayeredL16

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GenericOrbit OG.LayeredL12

variable (ANF BNF : Fin 3 → Fin 3 → ℚ)
  (u v a0 b0 a1 b1 x : Fin 3 → ℚ) (up vp c0 d0 c1 d1 y : Fin 3 → ℚ)

/-- [NF,2F] functional is in rejects9 (4th insert). -/
theorem NF2F_mem_rejects9 :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y
        [(none, false), (some 2, false)]
      ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y := by
  classical
  show c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y
      [(none, false), (some 2, false)]
    ∈ insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [NF])
      (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)])
        (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 1, false)])
          (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y
            [(none, false), (some 2, false)]) _)))
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_self _ _)))

/-- [NF,2T] functional is in rejects9 (5th insert). -/
theorem NF2T_mem_rejects9 :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y
        [(none, false), (some 2, true)]
      ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y := by
  classical
  show c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y
      [(none, false), (some 2, true)]
    ∈ insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [NF])
      (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)])
        (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 1, false)])
          (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y
            [(none, false), (some 2, false)])
            (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y
              [(none, false), (some 2, true)]) _))))
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))

end OG.LayeredL16
