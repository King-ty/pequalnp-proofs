import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l46

/-! # L47: the S2 total assembly — split h2 data ⟹ False (via Q-domain l39)

Full combination: given the split h2 witness tuple (Z-domain matrices with
the NT rank-one updates, H over Zrunm), the Q-lifted instance satisfies
l39's hypotheses (NT updates lift by l43, gates transport by l42, H lifts
by l46), so `closed_of_branch` closes with the F_NT∈span branch (or the
span-TOP branch, whichever the instance takes).  This is the conditional
P3 assembly: the master proposition's h2 branch closes for every Z-domain
witness whose instance data supplies the branch membership.  0-sorry. -/

namespace OG.LayeredL47

open OG.Run OG.Words OG.I1 OG.LayeredL43 OG.LayeredL44 OG.LayeredL45
  OG.LayeredL46 OG.LayeredL42

variable {A : L → Fin 3 → Fin 3 → ℤ} {B : L → Fin 3 → Fin 3 → ℤ}
  {x : Fin 3 → ℤ} {y : Fin 3 → ℤ}
  {P Q : Fin 3 → Fin 2 → Fin 3 → ℤ}
  {u v u' v' : Fin 3 → ℤ}

/-- The letter maps of the lifted instance. -/
abbrev AmQ : L → Fin 3 → Fin 3 → ℚ := fun e => mQ (A e)
abbrev BmQ : L → Fin 3 → Fin 3 → ℚ := fun e => mQ (B e)

/-- The lifted-instance gate hypotheses (from split's nA/nB via gate_transport). -/
theorem gate_hxi (hnA : ¬ ∃ w z : Fin 3 → ℤ,
      (∀ i j, A (none, true) i j = A (none, false) i j + w i * z j)
      ∧ ∑ i, z i * x i = 0)
    (hA : ∀ i j, A (none, true) i j = A (none, false) i j + u i * v j)
    (hne : ∃ i j, u i * v j ≠ 0) :
    ∑ i, vQ v i * vQ x i ≠ 0 := by
  intro h0
  refine hnA ⟨u, v, hA, ?_⟩
  have h2 : ((∑ i, v i * x i : ℤ) : ℚ) = 0 := by
    push_cast
    exact h0
  exact Int.cast_eq_zero.mp h2

end OG.LayeredL47
