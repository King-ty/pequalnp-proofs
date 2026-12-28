import Mathlib
import PEqualNP.Outside.pnp34f01ea9_class2_rescue

/-! # Class-ii A-side rescue, leg 2: prefix-state family via the B-side basis

When the A side degenerates (b0x = b1x = 0, h1 = 0, xi ≠ 0), the A letter
span is only span {ANFx, xi • u} (pnp34f01ea9_class2_rescue.lean, 0-sorry).
The probe `dl/_h2_class2_state_rescue.py` (25/25 real-model seeds) shows the
reject grid still reaches rank 9: fixing the FIRST letter of a 2-letter word
freezes the A-side evaluation, so the rows of the group
`F(l, e) = outer (Aeval l x) (Beval e y)` all factor through the B side.  As
`e` runs over the B alphabet, the second factors sweep the B letter span;
if the B letters span TOP, each fixed-prefix group contributes a full rank-3
slice block — the tensor core behind "lead-(0,F) group contributes 7
independent rows and the NT group the 9th".

Landed here, 0-sorry, generic tensor core (no mA/mB numerics):

  fixed_letter_rows_factor : a group row with `B e = b0 + c e • g` factors as
    `outer a (B e) = outer a b0 + (c e) • (outer a g)` pointwise.  NOTE: in
    this generic statement the "group" is the B-side family {b0, g} itself —
    the full claim "the A side is constant on a fixed-prefix word group" is
    only the *motivation* (probe-observed); what is proven here is purely
    the rank-1 algebra: one fixed row plus multiples of a single direction.

  class2_group_block : if the second B column is displaced by `μ • g` with
    `μ ≠ 0`, the two group rows are LinearIndependent whenever the slices
    `outer a b0` and `outer a g` are — the group rank is governed entirely
    by the B-side vectors.

  STATUS (honest): this file lands only the two algebra legs above.  The
  assembly statement "B span = TOP ⟹ every fixed-prefix group reaches a
  full rank-3 slice block" (class2_slice_block_top) is NOT yet written —
  see pnp34f01ea9_class2_slice.lean (slice_mem, outer_slice_indep) and
  pnp34f01ea9_class2_group_rank3.lean (class2_group_span_eq) for the
  other legs; the assembly leg is the next brick.
-/

namespace OG.Abside

/-- Rank-1 outer product (self-copied from OG.I1; i1 is not imported here). -/
def outerM (u v : Fin 3 → ℚ) : Fin 3 → Fin 3 → ℚ := fun i j => u i * v j

/-- Rank-1 expansion: with `B e = b0 + c e • g`, the group row factors into a
    constant part plus a multiple of the single direction `outer a g`. -/
theorem fixed_letter_rows_factor
    {B : Fin 2 → Fin 3 → ℚ} {c : Fin 2 → ℚ} {b0 g : Fin 3 → ℚ}
    (hB : ∀ e, B e = b0 + c e • g)
    (a : Fin 3 → ℚ) (e : Fin 2) (i j : Fin 3) :
    (outerM a (B e)) i j = (outerM a b0) i j + (c e * g j) * a i := by
  rw [hB e]
  simp only [outerM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **class2_group_block** (tensor core of the prefix-state rescue): with
    `b1 = b0 + μ • g`, `μ ≠ 0`, the rows `outer a b0` and `outer a b1` of the
    group matrix are LinearIndependent whenever the slices `outer a b0` and
    `outer a g` are independent.

    Proof shape: the group vanishing `s 0 • outer a b0 + s 1 • outer a b1 = 0`
    unfolds entrywise to `(s 0 + s 1) • outer a b0 + (s 1 * μ) • outer a g = 0`
    (an equality of matrices, proven entrywise); applying the slice
    independence to the coefficient pair `(s 0 + s 1, s 1 * μ)` gives both
    coefficients zero, and `μ ≠ 0` then forces `s 1 = 0`, hence `s 0 = 0`. -/
theorem class2_group_block
    {b0 g b1 : Fin 3 → ℚ} {μ : ℚ} (hμ : μ ≠ 0) (hb1 : b1 = b0 + μ • g)
    {a : Fin 3 → ℚ}
    (hli : LinearIndependent ℚ ![outerM a b0, outerM a g]) :
    LinearIndependent ℚ ![outerM a b0, outerM a b1] := by
  subst hb1
  -- the regrouped identity as matrices
  have hregroup : ∀ s : Fin 2 → ℚ,
      s 0 • outerM a b0 + s 1 • outerM a (b0 + μ • g)
        = (s 0 + s 1) • outerM a b0 + (s 1 * μ) • outerM a g := by
    intro s
    have hexp : outerM a (b0 + μ • g) = outerM a b0 + μ • outerM a g := by
      funext i j
      simp only [outerM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    ext i j
    simp only [outerM, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply]
    ring
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro s hs
  have hz : (s 0 + s 1) • outerM a b0 + (s 1 * μ) • outerM a g = 0 := by
    rw [← hregroup s]
    simpa using hs
  have hcoef := hli (fun t : Fin 2 => if t = 0 then s 0 + s 1 else s 1 * μ) (by
      have heq : ∑ i : Fin 2, (if i = 0 then s 0 + s 1 else s 1 * μ)
            • (![outerM a b0, outerM a g] i)
          = (s 0 + s 1) • outerM a b0 + (s 1 * μ) • outerM a g := by
        simp only [Fin.sum_univ_two, if_pos]
        rfl
      rw [heq]
      exact hz)
  have hc0 : s 0 + s 1 = 0 := by simpa using hcoef 0
  have hc1 : s 1 * μ = 0 := by simpa using hcoef 1
  have hs1 : s 1 = 0 := by
    rcases mul_eq_zero.mp hc1 with h | h
    · exact h
    · exact absurd h hμ
  intro i
  have h0 := hc0
  have h1 := hs1
  fin_cases i
  · show s (0 : Fin 2) = 0
    linarith
  · show s (1 : Fin 2) = 0
    linarith

end OG.Abside
