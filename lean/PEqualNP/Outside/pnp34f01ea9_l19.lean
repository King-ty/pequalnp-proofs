import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l18

/-! # L19: generic span-TOP certificate interface (shape theorem)

The per-instance det-certificate route's consumption interface: a span-TOP
proof for ANY carrier set that contains the reject-word functionals lifts to
rejects9 (and hence closes the generic branch via generic_branch_of_span_top's
hfull).  This packages the interface used by instance files
(fittrue_close_s10310 style: instance supplies 9 basis matrices + certificates
Ek k = ∑ c • word functional; here we provide the transport glue).

Generic piece: if every element of a Finset family lies in span(rejects9),
then span TOP transfers from the family to rejects9.  0-sorry. -/

namespace OG.LayeredL19

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL12 OG.LayeredL18

variable (ANF BNF : Fin 3 → Fin 3 → ℚ)
  (u v a0 b0 a1 b1 x : Fin 3 → ℚ) (up vp c0 d0 c1 d1 y : Fin 3 → ℚ)

/-- Certificate interface: a 9-family of matrices spanning TOP, each member
    in span(rejects9), yields span(rejects9) = TOP.  (Restatement of
    span_top_of_certs specialized to rejects9 at the generic pair; the
    instance file supplies hE + hmem.) -/
theorem rejects9_span_top_of_certs
    (E : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hE : Submodule.span ℚ (Set.range E) = ⊤)
    (hmem : ∀ k, E k ∈ Submodule.span ℚ
      (↑(rejects9 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y) :
        Set (Fin 3 → Fin 3 → ℚ))) :
    Submodule.span ℚ (↑(rejects9 (AmatG ANF u v a0 b0 a1 b1)
        (BmatG BNF up vp c0 d0 c1 d1) x y) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  span_top_of_certs (rejects9 (AmatG ANF u v a0 b0 a1 b1)
    (BmatG BNF up vp c0 d0 c1 d1) x y) E hE hmem

/-- Certificate interface for the 11-word carrier set (covers the residual
    instances where rejects9 alone degenerates). -/
theorem rejects11_span_top_of_certs
    (E : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hE : Submodule.span ℚ (Set.range E) = ⊤)
    (hmem : ∀ k, E k ∈ Submodule.span ℚ
      (↑(rejects11 (AmatG ANF u v a0 b0 a1 b1) (BmatG BNF up vp c0 d0 c1 d1) x y) :
        Set (Fin 3 → Fin 3 → ℚ))) :
    Submodule.span ℚ (↑(rejects11 (AmatG ANF u v a0 b0 a1 b1)
        (BmatG BNF up vp c0 d0 c1 d1) x y) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  span_top_of_certs (rejects11 (AmatG ANF u v a0 b0 a1 b1)
    (BmatG BNF up vp c0 d0 c1 d1) x y) E hE hmem

end OG.LayeredL19
