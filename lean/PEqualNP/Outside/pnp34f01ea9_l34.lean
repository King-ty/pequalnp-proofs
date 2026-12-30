import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l33

/-! # L34: the x=0 / y=0 H-exclusion (X-class one-liner)

If the probe vector x (or y) vanishes, then every word functional vanishes
(F_w = outerM(A_w x)(B_w y) = 0), in particular F_[NT] = 0 — contradicting
H's ← direction (Acc [NT] 2 ⟹ F_[NT] ≠ 0).  This disposes of the X-class
(8 of 9 deficient instances) in one line.  0-sorry. -/

namespace OG.LayeredL34

open OG.Run OG.Words OG.I1 OG.SpanTop

variable (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
  (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)

/-- If x = 0 then every runm A x w = 0, so F_w = 0 for every w. -/
theorem runm_zero_start (A : L → Fin 3 → Fin 3 → ℚ) (w : List L) :
    runm A 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    show runm A (fun i => ∑ j, A e i j * (0 : Fin 3 → ℚ) j) w = 0
    have h01 : (fun i => ∑ j, A e i j * (0 : Fin 3 → ℚ) j) = 0 := by
      funext i
      simp
    rw [h01, ih]

theorem Fw_zero_of_x_zero (hx : x = 0) (w : List L) :
    (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) = 0 := by
  subst hx
  rw [runm_zero_start]
  simp

/-- If y = 0 then every runm B y w' = 0, so F_w = 0 for every w. -/
theorem Fw_zero_of_y_zero (hy : y = 0) (w : List L) :
    (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) = 0 := by
  have hz : runm B 0 w.reverse = 0 := runm_zero_start B w.reverse
  subst hy
  rw [hz]
  simp

/-- X-class exclusion: x = 0 contradicts H at [NT]. -/
theorem false_of_x_zero
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (hx : x = 0) : False :=
  absurd (Fw_zero_of_x_zero A B x y P Q hx [NT]) (by
    have h2 : (∑ k, (∑ i, P 2 k i * runm A x [NT] i)
        * (∑ j, Q 2 k j * runm B y [NT].reverse j)) ≠ 0 :=
      (H [NT]).mpr (nt_acc 2)
    exact absurd (Fw_zero_of_x_zero A B x y P Q hx [NT]) h2)

/-- X-class exclusion: y = 0 contradicts H at [NT]. -/
theorem false_of_y_zero
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (hy : y = 0) : False :=
  absurd (Fw_zero_of_y_zero A B x y P Q hy [NT]) (by
    have h2 : (∑ k, (∑ i, P 2 k i * runm A x [NT] i)
        * (∑ j, Q 2 k j * runm B y [NT].reverse j)) ≠ 0 :=
      (H [NT]).mpr (nt_acc 2)
    exact absurd (Fw_zero_of_y_zero A B x y P Q hy [NT]) h2)

end OG.LayeredL34
