import Mathlib

/-! Certificate interface for the generic reject-span-TOP lemma.

   A 9-word certificate is a family v : Fin 9 → (Fin 3 → Fin 3 → ℚ).
   If the flattened 9×9 coordinate matrix has nonzero det, the nine
   functionals are linearly independent in the 9-dimensional matrix space,
   hence their span is TOP.  This is the abstract interface consumed by the
   per-case certificates of the generic span-TOP proof.  0-sorry. -/

namespace OG.CertInterface

def coord9 (f : Fin 3 → Fin 3 → ℚ) (k : Fin 9) : ℚ :=
  f ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩

theorem span_top_of_cert (v : Fin 9 → Fin 3 → Fin 3 → ℚ)
    (hdet : (Matrix.of fun i k => coord9 (v i) k).det ≠ 0) :
    Submodule.span ℚ (Set.range v) = ⊤ := by
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set Mx : Matrix (Fin 9) (Fin 9) ℚ := Matrix.of fun i k => coord9 (v i) k with hMx
    have hmul : Matrix.mulVec (Matrix.transpose Mx) c = 0 := by
      funext k
      have h1 := congrFun (congrFun hc ⟨k.val / 3, by omega⟩) ⟨k.val % 3, by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hMx, Matrix.of_apply,
        coord9, mul_comm] using h1
    have hunit : IsUnit (Matrix.transpose Mx) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact Ne.isUnit hdet
    have hinj : Function.Injective (fun c => Matrix.mulVec (Matrix.transpose Mx) c) :=
      Matrix.mulVec_injective_iff_isUnit.mpr hunit
    have hβ : (fun c => Matrix.mulVec (Matrix.transpose Mx) c) c
        = (fun c => Matrix.mulVec (Matrix.transpose Mx) c) 0 := by
      show Matrix.mulVec (Matrix.transpose Mx) c = Matrix.mulVec (Matrix.transpose Mx) 0
      rw [hmul, Matrix.mulVec_zero]
    have h0 : c = 0 := hinj hβ
    intro i
    exact congrFun h0 i
  have hcard : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = 9 := by
    rw [finrank_span_eq_card hli]
    simp
  have htop : Module.finrank ℚ (Fin 3 → Fin 3 → ℚ) = 9 := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  exact Submodule.eq_top_of_finrank_eq (by rw [hcard, htop])

end OG.CertInterface
