import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l36

/-! # L37: full branch closure for the draw-480 instance (hist. t=798) — l32 consumed with the l36 instance

The Y-class (pool rank 6 < 9) instance (draw 480, hist. t=798) closes: l36 supplies
F_[NT] ∈ span(rejects9) (exact coefficient table), l32 turns it into the
score-bridge contradiction.  This is the first non-TOP (deficient) instance
closed end-to-end; combined with the certificate route (l19/l20, 22
instances) and the X-class exclusion (l34/l35), all three closure branches
have working Lean instances.  0-sorry. -/

namespace OG.LayeredL37

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL36

/-- **The draw-480 (hist. t=798) closure**: H + F_NT∈span(rejects9) ⟹ False. -/
theorem generic_branch_T
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm AmatT xT w i)
        * (∑ j, Q 2 k j * runm BmatT yT w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.LayeredL32.false_of_FNT_mem_span AmatT BmatT xT yT P Q H FNT_mem_span_T

end OG.LayeredL37
