import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l43
import PEqualNP.Outside.pnp34f01ea9_run2

/-! # L44: runm lift — runm(mQ A)(vQ x) w = cast(runm A x w)

Completes the Z→Q transport for word runs: the Q-domain run of the lifted
letter map on the lifted vector equals the cast of the Z-domain run.  By
induction on the word via runm_cons' (run2).  With this, the H score
functional transports: F^Q_w = cast(F^Z_w), so H over ℤ implies H over ℚ
at the lifted instance.  0-sorry. -/

namespace OG.LayeredL44

open OG.Run OG.Words OG.I1 OG.LayeredL43

variable {A : L → Fin 3 → Fin 3 → ℤ}

/-- Z-domain run (the master skeleton's run, not available as a def there). -/
def Zrunm (A : L → Fin 3 → Fin 3 → ℤ) (x : Fin 3 → ℤ) (w : List L) :
    Fin 3 → ℤ := w.foldl (fun t e i => ∑ j, A e i j * t j) x

theorem Zrunm_cons (A : L → Fin 3 → Fin 3 → ℤ) (x : Fin 3 → ℤ) (e : L) (w : List L) :
    Zrunm A x (e :: w) = Zrunm A (fun i => ∑ j, A e i j * x j) w := rfl

/-- runm lift by induction on the word, x generalized. -/
theorem runm_lift : ∀ (w : List L) (x : Fin 3 → ℤ),
    runm (fun e => mQ (A e)) (vQ x) w = vQ (Zrunm A x w) := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons e w ih =>
    intro x
    show runm (fun e => mQ (A e))
      (fun i => ∑ j, mQ (A e) i j * vQ x j) w = vQ (Zrunm A x (e :: w))
    have hstep : (fun i => ∑ j, mQ (A e) i j * vQ x j)
        = vQ (fun i => ∑ j, A e i j * x j) := by
      funext i
      simp only [vQ, Finset.sum_apply]
      rw [Int.cast_sum]
      push_cast
      rfl
    rw [hstep, ih]
    rfl

end OG.LayeredL44
