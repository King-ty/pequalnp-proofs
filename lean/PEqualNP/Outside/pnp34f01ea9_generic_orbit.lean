import Mathlib

/-!
# Generic orbit lemmas (OG.GenericOrbit)

Small self-contained block: affine maps on `Fin 3 → ℚ` built from an
"affine normal form" (ANF) base map plus rank-one updates, and the basic
orbit difference identity `A2T z i - A2F z i = u i * ∑ j, v j * z j`.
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

end OG.GenericOrbit
