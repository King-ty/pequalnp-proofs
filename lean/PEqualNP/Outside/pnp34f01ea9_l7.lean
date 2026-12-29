import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l6

/-! # L7: det[A2F,u,a0] is x-linear (three-coefficient decomposition)

Exact check (dl/_l7_det.out): det[A2F ANF x, u, a0] = ∑ j, x j * D j with
`D j = det[ANF col j, u, a0]` (column 0 of the matrix is ANF·x, linear in x;
multilinearity of det in a single column).  Combined with l6's
`li_of_gates`, the orbit-triple LI gate at any fit instance is:

    xi ≠ 0 ∧ b0x ≠ 0 ∧ (∑ j, x j * D j) ≠ 0

— all single scalars, with D 0..2 as three instance-coefficient data points
(the "det = ∏ per-class scalars, remainder = 3-coefficient linear form"
shape). -/

namespace OG.LayeredL7

open OG.GenericOrbit OG.LayeredL6 Matrix

variable (ANF : Fin 3 → Fin 3 → ℚ) (u a0 x : Fin 3 → ℚ)

/-- The j-th coefficient: det[ANF col j, u, a0]. -/
def Dcoef (j : Fin 3) : ℚ :=
  (Matrix.of fun i k => (![fun i => ANF i j, u, a0] k) i).det

/-- det[A2F ANF x, u, a0] = ∑ j, x j * Dcoef j (x-linearity). -/
theorem det_ref_linear :
    (Mref ANF u a0 x).det = ∑ j, x j * Dcoef ANF u a0 j := by
  have hdet := Matrix.det_fin_three (Mref ANF u a0 x)
  rw [hdet]
  simp only [Mref_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two]
  simp only [A2F, Fin.sum_univ_three]
  unfold Dcoef
  simp only [Matrix.of_apply, Matrix.det_fin_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two,
    Fin.sum_univ_three]
  ring

end OG.LayeredL7
