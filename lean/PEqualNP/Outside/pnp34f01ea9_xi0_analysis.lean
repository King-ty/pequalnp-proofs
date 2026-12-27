import Mathlib
import PEqualNP.Outside.pnp34f01ea9_i1

/-! ξ=0 branch obstruction analysis (generic, no instance data).

   Under ξ = vᵀx = 0 the fit difference gives (i1):
     F_[NT] = F_[NF∘0F] + ν • (a_NF x ⊗ u').
   If C annihilates the rejected word functional F_[NF∘0F] while the accepted
   score at [NT] is nonzero, then the vector `outerM (mv A_NF x) u'` has
   NONZERO pairing — i.e. it can NOT be killed by reject-span membership.
   Consequence: the ξ=0 kill (xi0_kill) cannot be fed by a one-word
   certificate; it needs a reject-span-TOP fact for a set that does not
   contain F_[NF∘0F] as an obstacle, or a different annihilator argument.
   Recorded as a machine-checked obstruction lemma.  0-sorry. -/

namespace OG.Xi0Analysis

open OG.I1 OG.Degen

theorem xi0_obstruction (A_NF A_NT B0 B_NT C : Fin 3 → Fin 3 → ℚ)
    (u v u' v' x y : Fin 3 → ℚ)
    (hA : A_NT = A_NF + outerM u v) (hB : B_NT = B0 + outerM u' v')
    (hxi : ∑ j, v j * x j = 0) (hnu : ∑ j, v' j * y j ≠ 0)
    (hrF : pair C (outerM (mv A_NF x) (mv B0 y)) = 0)
    (hNT : pair C (outerM (mv A_NT x) (mv B_NT y)) ≠ 0) :
    pair C (outerM (mv A_NF x) u') ≠ 0 := by
  have hI := i1 A_NF A_NT B0 B_NT u v u' v' x y hA hB hxi
  intro hX
  have hsplit : pair C (outerM (mv A_NT x) (mv B_NT y))
      = pair C (outerM (mv A_NF x) (mv B0 y))
        + (∑ j, v' j * y j) * pair C (outerM (mv A_NF x) u') := by
    rw [hI, pair_add, pair_smul]
  simp only [hX, hrF, zero_add, mul_zero] at hsplit
  exact hNT hsplit

end OG.Xi0Analysis
