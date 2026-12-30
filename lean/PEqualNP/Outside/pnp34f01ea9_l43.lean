import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l42
import PEqualNP.Outside.pnp34f01ea9_run2

/-! # L43: the Z→Q lift lemma for the NT update (S2 bridge, key step)

If the Z-domain matrices satisfy A_NT = A_NF + u⊗v (integer rank-one update),
then the Q-lifts (entrywise cast) satisfy the same identity over ℚ, with
lifted vectors uQ = cast∘u, vQ = cast∘v.  This is the transport step that
lets the ℚ-domain closure engines (l32/l39/l40) consume ℤ-domain fit
witnesses.  Generalizes the fittrue_chain pattern (AmatQ from Amat).
0-sorry. -/

namespace OG.LayeredL43

open OG.Run OG.Words OG.I1

variable {A_NF A_NT : Fin 3 → Fin 3 → ℤ} {u v : Fin 3 → ℤ}

/-- Q-lifts of Z matrices/vectors. -/
def mQ (M : Fin 3 → Fin 3 → ℤ) : Fin 3 → Fin 3 → ℚ := fun i j => (M i j : ℚ)
def vQ (t : Fin 3 → ℤ) : Fin 3 → ℚ := fun i => (t i : ℚ)

/-- The NT update lifts: (A_NT - A_NF = u⊗v over ℤ) ⟹ same over ℚ. -/
theorem NT_update_lift
    (h : ∀ i j, A_NT i j = A_NF i j + u i * v j) :
    ∀ i j, mQ A_NT i j = mQ A_NF i j + vQ u i * vQ v j := by
  intro i j
  simp only [mQ, vQ]
  rw [h]
  push_cast
  ring

/-- mv of the lift: mQ-mv agrees with Z-mv cast (needed for runm transport). -/
theorem mv_lift (M : Fin 3 → Fin 3 → ℤ) (x : Fin 3 → ℤ) (i : Fin 3) :
    mv (mQ M) (vQ x) i = ((∑ j, M i j * x j : ℤ) : ℚ) := by
  simp only [mv, mQ, vQ, Finset.sum_apply]
  rw [Int.cast_sum]
  push_cast
  rfl

end OG.LayeredL43
