import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l40
import PEqualNP.Outside.pnp34f01ea9_fittrue_close_s10310

/-! # L41: h1-branch vacuity at the s10310 instance

The split theorem routes on xi = v·x: the h1 (degenerate) branch applies only
when xi = 0 or nu = 0.  At the s10310 instance both gates are nonzero
(xiQ_ne_zero, nuQ_ne_zero in FitTrueCloseS10310), so the h1 branch is
VACUOUS there — the assembly needs only the h2 (generic) branch, which the
certificate route (l20 generic_branch_S101) closes.

This brick states the vacuity observation formally.  0-sorry. -/

namespace OG.LayeredL41

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL40 OG.FitTrueCloseS10310
  OG.FitTrueChainS10310

/-- h1-branch vacuity: with xi ≠ 0 and nu ≠ 0, the degenerate hypothesis
    (xi = 0 with the same update vectors) is unsatisfiable. -/
theorem h1_vacuous_s10310
    (u v : Fin 3 → ℚ)
    (hxi : ∑ i, v i * vxQ i ≠ 0)
    (hnu : ∑ i, vpQ i * vyQ i ≠ 0) :
    ¬ (∑ i, v i * vxQ i = 0 ∨ ∑ i, vpQ i * vyQ i = 0) := by
  rintro (h | h)
  · exact hxi h
  · exact hnu h

end OG.LayeredL41
