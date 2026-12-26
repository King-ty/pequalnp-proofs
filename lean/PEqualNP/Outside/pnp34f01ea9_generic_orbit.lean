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

end OG.GenericOrbit
