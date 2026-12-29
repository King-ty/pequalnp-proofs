import Mathlib
import PEqualNP.Outside.pnp34f01ea9_class2_states
import PEqualNP.Outside.pnp34f01ea9_class2_slice
import PEqualNP.Outside.pnp34f01ea9_class2_group_rank3

/-! # Class-ii rescue, leg 5: group slice-top assembly

The assembly leg the states-header STATUS promised: B span = TOP ⟹ every
fixed-prefix group reaches a full rank-3 slice block.

  group_rows_plus_w_independent : the three vectors {outerM a b0,
  outerM a (b0 + μ • g), outerM a w} are LinearIndependent whenever
  {outerM a b0, outerM a g, outerM a w} are (and μ ≠ 0).  Route: the rank-1
  expansion outer a (b0 + μ•g) = outer a b0 + μ • outer a g regroups any
  vanishing combination into the slice-triple coordinates
  (s0+s1, s1*μ, s2); slice LI + μ ≠ 0 forces all three to zero.  (The
  abstract "swap an equal-span generator" form is FALSE as stated — when
  v = α u the family {u, v, w} is dependent — so the lemma is stated in
  the concrete application form where the second relation is μ ≠ 0.)
  No sorry.
-/

namespace OG.Abside

/-- **group_rows_plus_w_independent**: with `b1 = b0 + μ • g`, `μ ≠ 0`, the
    group triple {outer a b0, outer a b1, outer a w} is LinearIndependent
    whenever the slice triple {outer a b0, outer a g, outer a w} is.
    Proof shape (class2_group_block with a w leg bolted on): the rank-1
    expansion regroups the vanishing combination into slice coordinates,
    slice LI forces the regrouped coefficients to zero, and μ ≠ 0
    decouples s 1 from s 0. -/
theorem group_rows_plus_w_independent {b0 g w : Fin 3 → ℚ} {μ : ℚ}
    (hμ : μ ≠ 0) {a : Fin 3 → ℚ}
    (hli : LinearIndependent ℚ ![outerM a b0, outerM a g, outerM a w]) :
    LinearIndependent ℚ ![outerM a b0, outerM a (b0 + μ • g), outerM a w] := by
  -- the regrouped identity: group coordinates read off in slice coordinates
  have hregroup : ∀ s : Fin 3 → ℚ,
      s 0 • outerM a b0 + s 1 • outerM a (b0 + μ • g) + s 2 • outerM a w
        = (s 0 + s 1) • outerM a b0 + (s 1 * μ) • outerM a g + s 2 • outerM a w := by
    intro s
    have hexp : outerM a (b0 + μ • g) = outerM a b0 + μ • outerM a g := by
      funext i j
      simp only [outerM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    ext i j
    simp only [outerM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro s hs
  have hz : (s 0 + s 1) • outerM a b0 + (s 1 * μ) • outerM a g + s 2 • outerM a w = 0 := by
    have hexpand : ∑ x : Fin 3, s x • ![outerM a b0, outerM a (b0 + μ • g), outerM a w] x
        = s 0 • outerM a b0 + s 1 • outerM a (b0 + μ • g) + s 2 • outerM a w := by
      simp only [Fin.sum_univ_three]
      rfl
    have h0 := hs
    rw [hexpand] at h0
    rw [hregroup s] at h0
    exact h0
  have hcoef := hli (fun t : Fin 3 =>
    if t = 0 then s 0 + s 1
    else if t = 1 then s 1 * μ
    else s 2) (by
    have heq : ∑ i : Fin 3, (if i = 0 then s 0 + s 1
          else if i = 1 then s 1 * μ else s 2)
          • (![outerM a b0, outerM a g, outerM a w] i)
        = (s 0 + s 1) • outerM a b0 + (s 1 * μ) • outerM a g + s 2 • outerM a w := by
      simp only [Fin.sum_univ_three, if_pos]
      rfl
    rw [heq]
    exact hz)
  have hc0 : s 0 + s 1 = 0 := by simpa using hcoef (⟨0, by omega⟩ : Fin 3)
  have hc1 : s 1 * μ = 0 := by simpa using hcoef (⟨1, by omega⟩ : Fin 3)
  have hc2 : s 2 = 0 := by simpa using hcoef (⟨2, by omega⟩ : Fin 3)
  have hs1 : s 1 = 0 := by
    rcases mul_eq_zero.mp hc1 with h | h
    · exact h
    · exact absurd h hμ
  intro i
  have h0 := hc0
  have h1 := hs1
  have h2 := hc2
  fin_cases i
  · show s (0 : Fin 3) = 0
    linarith
  · show s (1 : Fin 3) = 0
    linarith
  · show s (2 : Fin 3) = 0
    linarith

end OG.Abside
