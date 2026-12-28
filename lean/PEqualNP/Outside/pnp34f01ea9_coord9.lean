import Mathlib

/-! The row-major flattening linear equivalence between 3×3 matrices and
    9-vectors, used to transport span-TOP facts between the flattened
    certificate space and the matrix space of word functionals.  0-sorry. -/

namespace OG.Coord9

def coord9 (f : Fin 3 → Fin 3 → ℚ) (k : Fin 9) : ℚ :=
  f ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩

def toFlat : (Fin 3 → Fin 3 → ℚ) →ₗ[ℚ] (Fin 9 → ℚ) where
  toFun f := coord9 f
  map_add' := by intro f g; funext k; simp [coord9, Pi.add_apply]
  map_smul' := by intro c f; funext k; simp [coord9, Pi.smul_apply, smul_eq_mul, mul_comm]

def fromFlat : (Fin 9 → ℚ) →ₗ[ℚ] (Fin 3 → Fin 3 → ℚ) where
  toFun g := fun i j => g ⟨3 * i.val + j.val, by omega⟩
  map_add' := by intro f g; funext i j; simp [Pi.add_apply]
  map_smul' := by intro c f; funext i j; simp [Pi.smul_apply, smul_eq_mul]

theorem left_inv (f : Fin 3 → Fin 3 → ℚ) : fromFlat (toFlat f) = f := by
  funext i j
  simp only [fromFlat, toFlat, LinearMap.coe_mk, AddHom.coe_mk, coord9]
  have hiLt := i.isLt
  have hjLt := j.isLt
  have hi : (⟨(3 * i.val + j.val) / 3, by omega⟩ : Fin 3) = i := Fin.ext (by simp only [Fin.val_mk]; omega)
  have hj : (⟨(3 * i.val + j.val) % 3, by omega⟩ : Fin 3) = j := Fin.ext (by simp only [Fin.val_mk]; omega)
  rw [hi, hj]

theorem right_inv (g : Fin 9 → ℚ) : toFlat (fromFlat g) = g := by
  funext k
  have hkLt := k.isLt
  simp only [fromFlat, toFlat, LinearMap.coe_mk, AddHom.coe_mk, coord9]
  have hk : (⟨3 * (k.val / 3) + k.val % 3, by omega⟩ : Fin 9) = k := Fin.ext (by simp only [Fin.val_mk]; omega)
  rw [hk]

theorem coord9E_inj : Function.Injective toFlat := by
  intro f g h
  have h1 : fromFlat (toFlat f) = fromFlat (toFlat g) := by rw [h]
  rw [left_inv f, left_inv g] at h1
  exact h1

/-- The flattening as a linear equivalence. -/
def coord9E : (Fin 3 → Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 9 → ℚ) where
  toLinearMap := toFlat
  invFun := fromFlat
  left_inv := left_inv
  right_inv := right_inv

end OG.Coord9
