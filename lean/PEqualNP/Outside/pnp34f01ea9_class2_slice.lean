import Mathlib
import PEqualNP.Outside.pnp34f01ea9_class2_states

/-! # Class-ii rescue, leg 3: the prefix-state group slice block is rank-3

Landing the probe result (dl/_h2_class2_state_rescue.py, 25/25 seeds):
when the A side degenerates, the rows of a fixed-prefix group still span a
full 3-dim slice block, because the B-side vectors sweep a TOP span.

Generic tensor statement (no numerics):

  slice_mem : the slice map v ↦ outerM a v transports span membership —
    v ∈ span S ⇒ outerM a v ∈ span (outerM a · S);

  outer_slice_indep : b0, g, w LinearIndependent and a i ≠ 0 for a witness i
    ⇒ outerM a b0, outerM a g, outerM a w LinearIndependent (entrywise
    leverage at row i forces the B-side combination to vanish).

Together: a TOP B span gives a rank-3 slice block for every prefix state —
the "lead-(0,F) group contributes 7 independent rows" tensor core.
-/

namespace OG.Abside

/-- Slice transport: v in the B span ⇒ outerM a v in the sliced span. -/
theorem slice_mem {S : Set (Fin 3 → ℚ)} {v : Fin 3 → ℚ} {a : Fin 3 → ℚ}
    (hv : v ∈ Submodule.span ℚ S) :
    outerM a v ∈ Submodule.span ℚ (outerM a '' S) := by
  induction hv using Submodule.span_induction with
  | mem w hw => exact Submodule.subset_span ⟨w, hw, rfl⟩
  | zero =>
      have h0 : outerM a 0 = (0 : Fin 3 → Fin 3 → ℚ) := by
        funext i j
        simp [outerM]
      rw [h0]
      exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
      have hexp : outerM a (x + y) = outerM a x + outerM a y := by
        funext i j
        simp only [outerM, Pi.add_apply]
        ring
      rw [hexp]
      exact Submodule.add_mem _ ihx ihy
  | smul c x _ ih =>
      have hexp : outerM a (c • x) = c • outerM a x := by
        funext i j
        simp only [outerM, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hexp]
      exact Submodule.smul_mem _ c ih

/-- Rank-3 slice core: b0, g, w LinearIndependent and a i ≠ 0 for a witness i
    ⇒ outerM a b0, outerM a g, outerM a w LinearIndependent.

    Proof shape: a vanishing combination `s 0 • outer a b0 + … = 0` read at
    row i gives `a i * (s 0 b0 j + s 1 g j + s 2 w j) = 0` at every column j;
    since a i ≠ 0 the B-side combination vanishes, so all s t = 0 by the
    independence of b0, g, w. -/
theorem outer_slice_indep {b0 g w a : Fin 3 → ℚ} (i : Fin 3) (hai : a i ≠ 0)
    (hli : LinearIndependent ℚ ![b0, g, w]) :
    LinearIndependent ℚ ![outerM a b0, outerM a g, outerM a w] := by
  rw [Fintype.linearIndependent_iff] at hli
  rw [Fintype.linearIndependent_iff]
  intro s hs
  -- entrywise leverage: hs read at row i, column j gives
  --   a i * (∑ t, s t * b_t j) = 0  (rank-1 factorization)
  have hent : ∀ j : Fin 3, a i * (∑ t : Fin 3, s t * (![b0, g, w] t) j) = 0 := by
    intro j
    have h0 : (∑ t : Fin 3, s t • outerM a (![b0, g, w] t)) i j = 0 := by
      have h3 := congrFun (congrArg (fun v : Fin 3 → Fin 3 → ℚ => v i) hs) j
      exact h3
    have hexpand : (∑ t : Fin 3, s t • outerM a (![b0, g, w] t)) i j
        = a i * (∑ t : Fin 3, s t * (![b0, g, w] t) j) := by
      simp only [Finset.sum_apply, outerM, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by ring)
    rw [hexpand] at h0
    exact h0
  -- B-side combination vanishes (a i ≠ 0): define the B-side vector and show it is 0
  have hBzero : (fun j => ∑ t : Fin 3, s t * (![b0, g, w] t) j) = 0 := by
    funext j
    have hnonneg := hent j
    rcases mul_eq_zero.mp hnonneg with h | h
    · exact absurd h hai
    · exact h
  have hvanish : ∑ t : Fin 3, s t • (![b0, g, w] t) = 0 := by
    have heq : ∑ t : Fin 3, s t • (![b0, g, w] t)
        = (fun j => ∑ t : Fin 3, s t * (![b0, g, w] t) j) := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.sum_apply]
    rw [heq]
    exact hBzero
  have hall := hli s hvanish
  intro t
  fin_cases t
  · exact hall 0
  · exact hall 1
  · exact hall 2
