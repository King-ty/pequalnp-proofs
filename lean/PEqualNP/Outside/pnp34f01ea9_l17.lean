import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l16
import PEqualNP.Outside.pnp34f01ea9_generic_orbit

/-! # L17: generic two-letter rejects9 membership, remaining four words

[NF,1F], [NF,1T], [NF,0F], [NF,0T] at the generic AmatG/BmatG pair via the
show-insert-chain route (insert positions 6..9).  Completes the 9/9 generic
word-provenance map.  0-sorry. -/

namespace OG.LayeredL17

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GenericOrbit OG.LayeredL12

variable (ANF BNF : Fin 3 → Fin 3 → ℚ)
  (u v a0 b0 a1 b1 x : Fin 3 → ℚ) (up vp c0 d0 c1 d1 y : Fin 3 → ℚ)

/-- [(none, false), (some 1, false)] functional is in rejects9 (insert #6). -/
theorem NF1F_mem_rejects9 :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, false)]
      ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y := by
  classical
  show c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, false)] ∈
    insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [NF])
      (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)])
        (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 1, false)])
          (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 2, false)])
            (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 2, true)])
              (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, false)]) _)))))
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))


/-- [(none, false), (some 1, true)] functional is in rejects9 (insert #7). -/
theorem NF1T_mem_rejects9 :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, true)]
      ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y := by
  classical
  show c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, true)] ∈
    insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [NF])
      (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)])
        (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 1, false)])
          (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 2, false)])
            (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 2, true)])
              (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, false)])
                (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, true)]) _))))))
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))


/-- [(none, false), (some 0, false)] functional is in rejects9 (insert #8). -/
theorem NF0F_mem_rejects9 :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 0, false)]
      ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y := by
  classical
  show c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 0, false)] ∈
    insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [NF])
      (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)])
        (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 1, false)])
          (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 2, false)])
            (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 2, true)])
              (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, false)])
                (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, true)])
                  (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 0, false)]) _)))))))
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))


/-- [(none, false), (some 0, true)] functional is in rejects9 (insert #9). -/
theorem NF0T_mem_rejects9 :
    c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 0, true)]
      ∈ rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y := by
  classical
  show c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 0, true)] ∈
    insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [NF])
      (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 0, false)])
        (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(some 1, false)])
          (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 2, false)])
            (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 2, true)])
              (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, false)])
                (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 1, true)])
                  (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 0, false)])
                    (insert (c2F (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y [(none, false), (some 0, true)]) _))))))))
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))

end OG.LayeredL17
