import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l6

/-! # L8: B-side orbit-triple, symmetric to l6/l7.

Exact checks (dl/_l8_det3.out): det{B0F, B0T, B1F} = ν·d0y·det[B0F,up,c0]
with ν = vp·y, d0y = d0·y; and det[B0F,up,c0] = ∑ j, y j · E j with
E j = det[BNF col j, up, c0].  So the B-side orbit LI gate is the same
single-scalar shape: ν ≠ 0 ∧ d0y ≠ 0 ∧ (∑ y j E j) ≠ 0. -/

namespace OG.LayeredL8

open OG.GenericOrbit OG.LayeredL6 Matrix

variable (BNF : Fin 3 → Fin 3 → ℚ) (up vp c0 d0 y : Fin 3 → ℚ)

def MBtrip : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => (![B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y] j) i

def MBref : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => (![B0F BNF y, up, c0] j) i

theorem MBtrip_apply (j i : Fin 3) :
    MBtrip BNF up vp c0 d0 y j i
      = (![B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y] i) j := by
  simp only [MBtrip, Matrix.of_apply]

theorem MBref_apply (j i : Fin 3) :
    MBref BNF up c0 y j i = (![B0F BNF y, up, c0] i) j := by
  simp only [MBref, Matrix.of_apply]

theorem col2_eq (nu : ℚ) (hnu : nu = ∑ j, vp j * y j) (i : Fin 3) :
    B0T up vp BNF y i = B0F BNF y i + nu * up i := by
  rw [hnu]
  simp only [B0T, B0F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem col3_eq (d0y : ℚ) (hd0y : d0y = ∑ j, d0 j * y j) (i : Fin 3) :
    B1F c0 d0 BNF y i = B0F BNF y i + d0y * c0 i := by
  rw [hd0y]
  simp only [B1F, B0F]
  ring

/-- E j = det[BNF col j, up, c0]. -/
def Ecoef (j : Fin 3) : ℚ :=
  (Matrix.of fun i k => (![fun i => BNF i j, up, c0] k) i).det

theorem det_MBtrip_eq (nu d0y : ℚ) (hnu : nu = ∑ j, vp j * y j)
    (hd0y : d0y = ∑ j, d0 j * y j) :
    (MBtrip BNF up vp c0 d0 y).det = nu * d0y * (MBref BNF up c0 y).det := by
  have hdet := Matrix.det_fin_three (MBtrip BNF up vp c0 d0 y)
  have hdetr := Matrix.det_fin_three (MBref BNF up c0 y)
  rw [hdet, hdetr]
  have hnu' : nu = ∑ j, vp j * y j := hnu
  have hd0y' : d0y = ∑ j, d0 j * y j := hd0y
  rw [hnu', hd0y']
  simp only [MBtrip_apply, MBref_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two]
  simp only [B0T, B0F, B1F]
  ring

theorem det_MBref_linear :
    (MBref BNF up c0 y).det = ∑ j, y j * Ecoef BNF up c0 j := by
  have hdet := Matrix.det_fin_three (MBref BNF up c0 y)
  rw [hdet]
  simp only [MBref_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two]
  simp only [B0F, Fin.sum_univ_three]
  unfold Ecoef
  simp only [Matrix.of_apply, Matrix.det_fin_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two,
    Fin.sum_univ_three]
  ring

/-- B-side orbit-triple LI gate: three single-scalar conditions. -/
theorem liB_of_gates (hnu : ∑ j, vp j * y j ≠ 0) (hd0y : ∑ j, d0 j * y j ≠ 0)
    (hdet : (MBref BNF up c0 y).det ≠ 0) :
    LinearIndependent ℚ ![B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y] := by
  have hdet' : (MBtrip BNF up vp c0 d0 y).det ≠ 0 := by
    rw [det_MBtrip_eq BNF up vp c0 d0 y (∑ j, vp j * y j) (∑ j, d0 j * y j) rfl rfl]
    exact mul_ne_zero (mul_ne_zero hnu hd0y) hdet
  have hunit : IsUnit (MBtrip BNF up vp c0 d0 y) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet')
  have hcol : (MBtrip BNF up vp c0 d0 y).col
      = ![B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y] := by
    funext j i
    simp only [Matrix.col, Matrix.transpose_apply, MBtrip, Matrix.of_apply]
  rw [← hcol]
  exact Matrix.linearIndependent_cols_of_isUnit hunit

end OG.LayeredL8
