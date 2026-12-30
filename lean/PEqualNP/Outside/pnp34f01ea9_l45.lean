import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l44
import PEqualNP.Outside.pnp34f01ea9_run2

/-! # L45: the score functional transport — F^Q_w = cast(F^Z_w)

With runm_lift (l44) the word runs transport; the score functional
F_w = (∑ k, out P w · out Q w.rev) transports componentwise: each factor
∑ i, P c k i * runm A x w i casts from the Z-domain value when P/Q are also
lifted entrywise.  This is the last component of the H bridge: a Z-domain
instance whose H holds gives a Q-domain instance whose H holds at the
lifted P/Q.  0-sorry. -/

namespace OG.LayeredL45

open OG.Run OG.Words OG.I1 OG.LayeredL43 OG.LayeredL44

variable {A : L → Fin 3 → Fin 3 → ℤ} {x : Fin 3 → ℤ}
  {B : L → Fin 3 → Fin 3 → ℤ} {y : Fin 3 → ℤ}
  {P Q : Fin 3 → Fin 2 → Fin 3 → ℤ}

/-- The Z-domain score of a word. -/
def Zscore (w : List L) : ℤ :=
  ∑ k : Fin 2, (∑ i, P 2 k i * Zrunm A x w i)
    * (∑ j, Q 2 k j * Zrunm B y w.reverse j)

/-- The Q-domain score of a word (lifted P/Q/A/B/x/y). -/
def Qscore (w : List L) : ℚ :=
  ∑ k : Fin 2, (∑ i, (P 2 k i : ℚ) * runm (fun e => mQ (A e)) (vQ x) w i)
    * (∑ j, (Q 2 k j : ℚ) * runm (fun e => mQ (B e)) (vQ y) w.reverse j)

/-- Each out-factor transports: ∑ i, P 2 k i * Zrunm A x w i casts. -/
theorem out_lift (w : List L) (k : Fin 2) :
    (∑ i, (P 2 k i : ℚ) * runm (fun e => mQ (A e)) (vQ x) w i)
      = ((∑ i, P 2 k i * Zrunm A x w i : ℤ) : ℚ) := by
  rw [runm_lift]
  simp only [vQ]
  rw [Int.cast_sum]
  simp only [Int.cast_mul]

/-- **The score transport**: Q-score = cast(Z-score). -/
theorem score_lift (w : List L) :
    Qscore (A := A) (B := B) (P := P) (Q := Q) (x := x) (y := y) w
      = (Zscore (A := A) (B := B) (P := P) (Q := Q) (x := x) (y := y) w : ℚ) := by
  unfold Qscore Zscore
  rw [Int.cast_sum]
  simp only [out_lift]
  push_cast
  rfl

end OG.LayeredL45
