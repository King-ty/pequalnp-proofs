import Mathlib
import PEqualNP.Outside.pnp34f01ea9_worddiff

/-! General letter-pair difference: if letter `t` is the T-update of letter
    `f` by the outer product `outerM wt st`, then for ANY tail word position
    (start vector z) the word functional difference is
    `(st . x) * (orbit direction wt composed through the tail)`.
    Covers all five letter pairs on both sides and all positions by varying
    the start vector.  0-sorry. -/

namespace OG.WordDiff

open OG.Run OG.Words OG.I1

variable (A : L → Fin 3 → Fin 3 → ℚ)

theorem letter_diff_gen (wt st : Fin 3 → ℚ) (t f : L)
    (h : A t = A f + outerM wt st) (e : L) (x : Fin 3 → ℚ) :
    runm A x [t, e] - runm A x [f, e]
      = (∑ j, st j * x j) • runm A wt [e] := by
  rw [runm_cons A x t [e], runm_cons A x f [e]]
  rw [← runm_sub A (mv (A t) x) (mv (A f) x) [e]]
  have hmv : mv (A t) x - mv (A f) x = (∑ j, st j * x j) • wt := by
    have hlin : mv (A t) x - mv (A f) x = mv (A t - A f) x := by
      funext i
      show (∑ j, A t i j * x j) - (∑ j, A f i j * x j) = ∑ j, (A t i j - A f i j) * x j
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hlin, h, add_sub_cancel_left, mv_outer]
  rw [hmv, runm_smul A _ wt [e]]

/-- First-position instance of the original decoupling. -/
theorem letter2_diff' (u v : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (e : L) (x : Fin 3 → ℚ) :
    runm A x [(none, true), e] - runm A x [(none, false), e]
      = (∑ j, v j * x j) • runm A u [e] :=
  letter_diff_gen A u v (none, true) (none, false) hu e x

/-- Second-position instance (tail variation): the start vector is the state
    after the head letter. -/
theorem letter2_diff_tail (wt st : Fin 3 → ℚ) (t f : L)
    (h : A t = A f + outerM wt st) (e : L) (x : Fin 3 → ℚ) :
    runm A x [e, t] - runm A x [e, f]
      = (∑ j, st j * (mv (A e) x) j) • wt := by
  rw [runm_cons A x e [t], runm_cons A (mv (A e) x) t []]
  rw [runm_cons A x e [f], runm_cons A (mv (A e) x) f []]
  rw [← runm_sub A (mv (A t) (mv (A e) x)) (mv (A f) (mv (A e) x)) []]
  have hmv : mv (A t) (mv (A e) x) - mv (A f) (mv (A e) x)
      = (∑ j, st j * (mv (A e) x) j) • wt := by
    have hlin : mv (A t) (mv (A e) x) - mv (A f) (mv (A e) x)
        = mv (A t - A f) (mv (A e) x) := by
      funext i
      show (∑ j, A t i j * mv (A e) x j) - (∑ j, A f i j * mv (A e) x j)
          = ∑ j, (A t i j - A f i j) * mv (A e) x j
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hlin, h, add_sub_cancel_left, mv_outer]
  rw [hmv, runm_smul A _ wt []]
  rfl

end OG.WordDiff
