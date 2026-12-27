import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop

/-! Word-difference decoupling: `runm` is linear in the start vector, so the
    difference of the word functionals `[(none,true), e]` and `[(none,false), e]`
    is exactly `xi • (orbit direction u composed with the letter e)`.  This
    produces pure orbit-direction products at arbitrary letter positions — the
    engine of the layered generic span-TOP proof.  0-sorry. -/

namespace OG.WordDiff

open OG.Run OG.Words OG.I1

variable (A : L → Fin 3 → Fin 3 → ℚ)

theorem runm_cons (x : Fin 3 → ℚ) (e : L) (w : List L) :
    runm A x (e :: w) = runm A (mv (A e) x) w := rfl

theorem runm_add (x1 x2 : Fin 3 → ℚ) (w : List L) :
    runm A (x1 + x2) w = runm A x1 w + runm A x2 w := by
  induction w generalizing x1 x2 with
  | nil => rfl
  | cons e w ih =>
    rw [runm_cons A, runm_cons A, runm_cons A, mv_add, ih]

theorem mv_neg' (M : Fin 3 → Fin 3 → ℚ) (x : Fin 3 → ℚ) :
    mv M (-x) = -mv M x := by
  funext i
  simp only [mv, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem mv_smul' (M : Fin 3 → Fin 3 → ℚ) (c : ℚ) (x : Fin 3 → ℚ) :
    mv M (c • x) = c • mv M x := by
  funext i
  simp only [mv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  ring
  ring

theorem runm_neg (x : Fin 3 → ℚ) (w : List L) :
    runm A (-x) w = -runm A x w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    rw [runm_cons A, runm_cons A, mv_neg', ih]

theorem runm_smul (c : ℚ) (x : Fin 3 → ℚ) (w : List L) :
    runm A (c • x) w = c • runm A x w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    rw [runm_cons A, runm_cons A, mv_smul', ih]

theorem runm_sub (z1 z2 : Fin 3 → ℚ) (w : List L) :
    runm A (z1 - z2) w = runm A z1 w - runm A z2 w := by
  have h : z1 - z2 = z1 + (-z2) := by ring
  rw [h, runm_add A, runm_neg A]
  ring

/-- The two-letter decoupling: swapping the head letter NF→NT shifts the start
    vector by `xi • u`, and linearity transports it through the tail letter. -/
theorem letter2_diff (u v : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (e : L) (x : Fin 3 → ℚ) :
    runm A x [(none, true), e] - runm A x [(none, false), e]
      = (∑ j, v j * x j) • runm A u [e] := by
  have h2 : runm A x [(none, true)] = mv (A (none, true)) x := rfl
  have h3 : runm A x [(none, false)] = mv (A (none, false)) x := rfl
  have hmv : mv (A (none, true)) x - mv (A (none, false)) x
      = (∑ j, v j * x j) • u := by
    rw [hu, mv_addM, mv_outer]
    funext i
    simp only [outerM, mv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      Finset.sum_sub_distrib]
    ring
  rw [runm_cons A x (none, true) [e], runm_cons A x (none, false) [e]]
  rw [← runm_sub A (mv (A (none, true)) x) (mv (A (none, false)) x) [e]]
  rw [hmv, runm_smul A _ u [e]]

end OG.WordDiff
