import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l45

/-! # L46: the H bridge — Z-domain H transports to the Q-domain instance

Given a Z-domain fit witness (A B x y P Q, with H over Zrunm), the Q-lifted
instance satisfies H over runm: since score_lift shows Qscore w = cast of
Zscore w, the ≠0 in ℤ casts to ≠0 in ℚ, and Acc is unchanged.  This closes
the S2 bridge: split's h2 data (ℤ-domain) can feed l39's closed_of_branch
(ℚ-domain) through this transport.  0-sorry. -/

namespace OG.LayeredL46

open OG.Run OG.Words OG.I1 OG.LayeredL43 OG.LayeredL44 OG.LayeredL45

variable {A : L → Fin 3 → Fin 3 → ℤ} {B : L → Fin 3 → Fin 3 → ℤ}
  {x : Fin 3 → ℤ} {y : Fin 3 → ℤ}
  {P Q : Fin 3 → Fin 2 → Fin 3 → ℤ}

/-- The Q-domain H at the lifted instance. -/
def HQ (w : List L) : Prop :=
  (∑ k : Fin 2, (∑ i, (P 2 k i : ℚ) * runm (fun e => mQ (A e)) (vQ x) w i)
    * (∑ j, (Q 2 k j : ℚ) * runm (fun e => mQ (B e)) (vQ y) w.reverse j)) ≠ 0

/-- **The H transport**: Z-domain H at w implies Q-domain H at w. -/
theorem H_transport (w : List L)
    (hz : (∑ k : Fin 2, (∑ i, P 2 k i * Zrunm A x w i)
      * (∑ j, Q 2 k j * Zrunm B y w.reverse j)) ≠ 0) :
    HQ (A := A) (B := B) (P := P) (Q := Q) (x := x) (y := y) w := by
  have h := score_lift (A := A) (B := B) (P := P) (Q := Q) (x := x) (y := y) w
  have hne : (Zscore (A := A) (B := B) (P := P) (Q := Q) (x := x) (y := y) w : ℚ)
      ≠ 0 := by
    unfold Zscore
    exact Int.cast_ne_zero.mpr hz
  show Qscore (A := A) (B := B) (P := P) (Q := Q) (x := x) (y := y) w ≠ 0
  rw [h]
  exact hne

end OG.LayeredL46
