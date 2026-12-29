import Mathlib
import PEqualNP.Outside.pnp34f01ea9_generic_orbit

/-! # L6: generic orbit-triple LI via column-addition determinant identity

Symbolic factorisation (dl/_det_sym3.out, exact check): the 3x3 matrix with
columns `A2F ANF x`, `A2T u v ANF x`, `A1F a0 b0 ANF x` has determinant
`xi * b0x * det[A2F ANF x, u, a0]` with `xi = v·x`, `b0x = b0·x` — because
`A2T = A2F + xi•u` and `A1F = A2F + b0x•a0` (column additions).  Hence the
orbit triple is LI iff `xi ≠ 0 ∧ b0x ≠ 0 ∧ det[A2F, u, a0] ≠ 0` — three
single-scalar gates, the "det = ∏(per-class non-vanishing scalars)" shape
the h2 generic attack needed (H2_WITNESS_BACKLOG P2). -/

namespace OG.LayeredL6

open OG.GenericOrbit Matrix

variable (ANF : Fin 3 → Fin 3 → ℚ) (u v a0 b0 x : Fin 3 → ℚ)

/-- The triple matrix whose columns are the three orbit images. -/
def Mtrip : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => (![A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x] j) i

/-- The reference matrix with plain direction columns. -/
def Mref : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => (![A2F ANF x, u, a0] j) i

theorem col2_eq (xi : ℚ) (hxi : xi = ∑ j, v j * x j) (i : Fin 3) :
    A2T u v ANF x i = A2F ANF x i + xi * u i := by
  rw [hxi]
  simp only [A2T, A2F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem col3_eq (b0x : ℚ) (hb0x : b0x = ∑ j, b0 j * x j) (i : Fin 3) :
    A1F a0 b0 ANF x i = A2F ANF x i + b0x * a0 i := by
  rw [hb0x]
  simp only [A1F]
  ring

/-- Entrywise form of Mtrip (j-row, i-col via vecCons chain). -/
theorem Mtrip_apply (j i : Fin 3) :
    Mtrip ANF u v a0 b0 x j i
      = (![A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x] i) j := by
  simp only [Mtrip, Matrix.of_apply]

theorem Mref_apply (j i : Fin 3) :
    Mref ANF u a0 x j i = (![A2F ANF x, u, a0] i) j := by
  simp only [Mref, Matrix.of_apply]

/-- **Column-addition identity (det form).**  det(Mtrip) = xi * b0x * det(Mref):
    two column-linearity steps (det_updateCol_add + det_updateCol_smul)
    sandwiched between two add-self invariances. -/
theorem det_Mtrip_eq (xi b0x : ℚ) (hxi : xi = ∑ j, v j * x j)
    (hb0x : b0x = ∑ j, b0 j * x j) :
    (Mtrip ANF u v a0 b0 x).det = xi * b0x * (Mref ANF u a0 x).det := by
  set M0 : Matrix (Fin 3) (Fin 3) ℚ := Mref ANF u a0 x with hM0def
  -- Column 1 of Mtrip is c1 + xi•u where c1 = M0 k 1 = u k; column 2 is
  -- c2 + b0x•a0.  First kill column 2's addition (add-self, needs the
  -- intermediate's col 2 = a0 + b0x•a0 whose det-add-self partner is a0's col
  -- — actually order matters: kill col 2 addition first (its det-add-self
  -- compares against col0 = A2F? no: add-self needs ADDING a multiple of
  -- another column OF THE SAME MATRIX).  Mtrip's col2 = c2 + b0x•a0; adding
  -- -b0x•(col a0) is not available as a column.  det_add linearity instead:
  -- det(M.updateCol 2 (f + g)) = det(M.updateCol 2 f) + det(M.updateCol 2 g).
  -- Apply to col2: f = col2, g = b0x•a0-col.  det(M.updateCol 2 (b0x•a0))
  --   = b0x * det(M.updateCol 2 a0).  Now M.updateCol 2 a0 has col2 = a0 = col
  -- of the *reference*; det(M.updateCol 2 a0) vs det M0 — M0.updateCol 2 a0 = M0
  -- (col 2 of M0 IS a0).  So the second term is b0x * det M0.  The first term
  -- det(M.updateCol 2 col2-original) keeps col2 = c2' and col1 = c1 + xi•u:
  -- repeat on col1: det = det(col1=c1) + xi det(col1=u).  det(col1=c1) with
  -- col2=c2' — but c1 = u and col2 = c2' = a0 — that's M0!  So:
  -- det Mtrip = det(M0 w/ col1=u, col2=a0 → i.e. M0 itself... ) + xi det(...u)
  -- The bookkeeping: after both linearities,
  -- det Mtrip = det M0' + xi*det M0'' + b0x*(...) etc. — the cross terms carry
  -- the same structure.  Direct clean route: unfold everything at Fin 3 via
  -- det_fin_three and ring-normalise — all 27 entries are explicit affine
  -- expressions; the identity is polynomial.  Use `simp [Mtrip, Mref, ...]` +
  -- `ring` after Matrix.det_fin_three.
  have hdet := Matrix.det_fin_three (Mtrip ANF u v a0 b0 x)
  have hdetr := Matrix.det_fin_three (Mref ANF u a0 x)
  rw [hdet, hdetr]
  have hxi' : xi = ∑ j, v j * x j := hxi
  have hb0x' : b0x = ∑ j, b0 j * x j := hb0x
  rw [hxi', hb0x']
  simp only [Mtrip_apply, Mref_apply]
  -- vecCons get 分量: 对 (i,j) 9 组合逐一给显式值, 用 fin_cases 结构 — 但这里
  -- det 表达式里的 get 是具体索引 0/1/2, vecCons 链归约:
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two]
  simp only [A2T, A2F, A1F]
  ring

/-- The orbit-triple LI gate: three single-scalar conditions. -/
theorem li_of_gates (hxi : ∑ j, v j * x j ≠ 0) (hb0x : ∑ j, b0 j * x j ≠ 0)
    (hdet : (Mref ANF u a0 x).det ≠ 0) :
    LinearIndependent ℚ ![A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x] := by
  have hprod : (∑ j, v j * x j) * (∑ j, b0 j * x j) ≠ 0 := mul_ne_zero hxi hb0x
  have hdet' : (Mtrip ANF u v a0 b0 x).det ≠ 0 := by
    rw [det_Mtrip_eq ANF u v a0 b0 x (∑ j, v j * x j) (∑ j, b0 j * x j) rfl rfl]
    exact mul_ne_zero (mul_ne_zero hxi hb0x) hdet
  have hunit : IsUnit (Mtrip ANF u v a0 b0 x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet')
  have hcol : (Mtrip ANF u v a0 b0 x).col = ![A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x] := by
    funext j i
    simp only [Matrix.col, Matrix.transpose_apply, Mtrip, Matrix.of_apply]
  rw [← hcol]
  exact Matrix.linearIndependent_cols_of_isUnit hunit

end OG.LayeredL6
