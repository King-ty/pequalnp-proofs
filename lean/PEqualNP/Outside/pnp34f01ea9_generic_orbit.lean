import Mathlib

/-!
# Generic orbit lemmas (OG.GenericOrbit)

Affine maps on `Fin 3 → ℚ` built from an "affine normal form" (ANF) base
map plus rank-one updates; orbit difference identity and the consequence
that the update direction `u` lies in the span of the orbit whenever the
dual pairing `∑ j, v j * x j` is nonzero.
-/

namespace OG.GenericOrbit

variable (a0 a1 b0 b1 u v x : Fin 3 → ℚ) (h0 : ℚ) (ANF : Fin 3 → Fin 3 → ℚ)

/-- Base affine map given by the matrix `ANF`. -/
def A2F (z : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => ∑ j, ANF i j * z j

/-- Rank-one update of `A2F` in direction `u`, dual vector `v`. -/
def A2T (z : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => A2F ANF z i + u i * (∑ j, v j * z j)

/-- `A2F` plus a rank-one update in direction `a0`, dual vector `b0`. -/
def A1F (z : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => A2F ANF z i + a0 i * (∑ j, b0 j * z j)

/-- `A1F` plus a rank-one update in direction `u`, dual vector `v + h0 • b0`. -/
def A1T (z : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => A1F a0 b0 ANF z i + u i * (∑ j, (v j + h0 * b0 j) * z j)

theorem orbit_diff_2T2F (z : Fin 3 → ℚ) (i : Fin 3) :
    A2T u v ANF z i - A2F ANF z i = u i * (∑ j, v j * z j) := by
  simp [A2T, A2F]

/-- The difference of the two orbit points equals `ξ • u` with `ξ = ∑ j, v j * x j`. -/
theorem orbit_diff_smul (x : Fin 3 → ℚ) :
    A2T u v ANF x - A2F ANF x = (∑ j, v j * x j) • u := by
  funext i
  simp [orbit_diff_2T2F, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_comm]

/-- If `ξ = v·x ≠ 0` and both orbit points span a set, so does `u`. -/
theorem u_in_orbit_span (hξ : ∑ j, v j * x j ≠ 0)
    (hx2F : A2F ANF x ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)))
    (hx2T : A2T u v ANF x ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ))) :
    u ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) := by
  have hdiff : A2T u v ANF x - A2F ANF x ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) := Submodule.sub_mem _ hx2T hx2F
  have hvec : A2T u v ANF x - A2F ANF x = (∑ j, v j * x j) • u := by
    funext i; simp [orbit_diff_2T2F, Pi.smul_apply, mul_comm]
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, v j * x j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hξ, one_smul] at h1
  exact h1

/-- The trivial spanning hypotheses of `u_in_orbit_span` hold automatically. -/
theorem u_in_orbit_span' (hξ : ∑ j, v j * x j ≠ 0) :
    u ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) :=
  u_in_orbit_span u v x ANF hξ
    (Submodule.subset_span (Or.inr rfl))
    (Submodule.subset_span (Or.inl rfl))

/-- Orbit difference identity for the `1F` update. -/
theorem orbit_diff_1F2F (z : Fin 3 → ℚ) :
    A1F a0 b0 ANF z - A2F ANF z = (∑ j, b0 j * z j) • a0 := by
  funext i
  simp [A1F, A2F, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- If `b0·x ≠ 0` then the update direction `a0` lies in the span of the orbit. -/
theorem a0_in_orbit_span (hb0x : ∑ j, b0 j * x j ≠ 0) :
    a0 ∈ Submodule.span ℚ ({A1F a0 b0 ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) := by
  have hdiff : A1F a0 b0 ANF x - A2F ANF x ∈
      Submodule.span ℚ ({A1F a0 b0 ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) :=
    Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl))
  have hvec : A1F a0 b0 ANF x - A2F ANF x = (∑ j, b0 j * x j) • a0 :=
    orbit_diff_1F2F a0 b0 ANF x
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, b0 j * x j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hb0x, one_smul] at h1
  exact h1

/-- The `0F` letter map: `A1F` plus a rank-one update in direction `a1`, dual `b1`. -/
def A0F (a0 a1 b0 b1 : Fin 3 → ℚ) (ANF : Fin 3 → Fin 3 → ℚ) (z : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => A1F a0 b0 ANF z i + a1 i * (∑ j, b1 j * z j)

/-- Orbit difference identity for the `0F` update. -/
theorem orbit_diff_0F1F (z : Fin 3 → ℚ) :
    A0F a0 a1 b0 b1 ANF z - A1F a0 b0 ANF z = (∑ j, b1 j * z j) • a1 := by
  funext i
  simp [A0F, A1F, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- If `b1·x ≠ 0` then the update direction `a1` lies in the span of the orbit. -/
theorem a1_in_orbit_span (hb1x : ∑ j, b1 j * x j ≠ 0) :
    a1 ∈ Submodule.span ℚ ({A0F a0 a1 b0 b1 ANF x, A1F a0 b0 ANF x} : Set (Fin 3 → ℚ)) := by
  have hdiff : A0F a0 a1 b0 b1 ANF x - A1F a0 b0 ANF x ∈
      Submodule.span ℚ ({A0F a0 a1 b0 b1 ANF x, A1F a0 b0 ANF x} : Set (Fin 3 → ℚ)) :=
    Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl))
  have hvec : A0F a0 a1 b0 b1 ANF x - A1F a0 b0 ANF x = (∑ j, b1 j * x j) • a1 :=
    orbit_diff_0F1F a0 a1 b0 b1 ANF x
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, b1 j * x j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hb1x, one_smul] at h1
  exact h1

end OG.GenericOrbit
