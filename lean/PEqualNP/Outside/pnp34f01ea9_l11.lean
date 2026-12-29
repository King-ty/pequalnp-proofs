import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l10

/-! # L11: generic hsub — single-letter word functionals ARE grid tensors

Foundation brick for the generic reject-span-TOP: the single-letter
functional `c2F [eA]` is exactly the orbit-grid tensor
`outerM (runm A x [eA]) (runm B y [eA])` (a single-letter word reverses
to itself).  Two-letter words are handled by the l10 suffix-difference
(next brick). -/

namespace OG.LayeredL11

open OG.Run OG.Words OG.I1 OG.SpanTop Matrix

variable (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)

/-- Single-letter word functional = orbit-grid tensor (diagonal of the
    grid: same letter on both sides, since [e].reverse = [e]). -/
theorem c2F_single_eq_grid (e : L) :
    c2F A B x y [e] = OG.I1.outerM (runm A x [e]) (runm B y [e]) := rfl

/-- General grid tensor from two letters (off-diagonal): the functional
    c2F [eA, eB'] with the reversal reassociation. -/
theorem c2F_pair_eq_grid (eA eB : L) :
    c2F A B x y [eA, eB]
      = OG.I1.outerM (mv (A eB) (mv (A eA) x)) (mv (B eA) (mv (B eB) y)) := by
  simp only [c2F, runm_two, List.reverse_cons]
  simp [runm_two]

end OG.LayeredL11
