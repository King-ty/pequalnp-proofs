import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop

/-! Unified branch reduction: `generic_branch_of_span_top` never uses the
    xi/nu-nonzero hypotheses (they appear as `_hxi`, `_hν` in its signature).
    Hence the split's h1 (xi=0 / nu=0) and h2 (generic) branches both reduce
    to ONE lemma: for an arbitrary fit instance, the full reject-word span is
    TOP.  This file records the cleaned wrapper.  0-sorry. -/

namespace OG.Unified

open OG.Run OG.Words OG.I1 OG.Degen OG.SpanTop

theorem generic_branch_unified
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (u v u' v' : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hsub : ∀ r ∈ rejects, ∃ w : List L, ¬ Acc w 2 ∧
      r = outerM (runm A x w) (runm B y w.reverse))
    (hfull : Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) = ⊤) : False := by
  have hrS : ∀ r ∈ rejects, pair (CofPQ P Q 2) r = 0 := by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := hsub r hr
    exact reject_pair_zero P Q 2 (runm A x w) (runm B y w.reverse) (Acc w 2)
      (H w) hw
  have hNTscore : (∑ k, (∑ i, P 2 k i * runm A x [NT] i)
      * (∑ j, Q 2 k j * runm B y [NT].reverse j)) ≠ 0 :=
    (H [NT]).mpr (nt_acc 2)
  have hsp := score_pair P Q 2 (runm A x [NT]) (runm B y [NT].reverse)
  have e1 : runm A x [NT] = mv (A (none, true)) x := rfl
  have e2 : runm B y [NT].reverse = mv (B (none, true)) y := rfl
  have hNTne : pair (CofPQ P Q 2)
      (outerM (mv (A (none, true)) x) (mv (B (none, true)) y)) ≠ 0 := by
    intro h; exact hNTscore (hsp.symm.trans h)
  exact generic_kill (CofPQ P Q 2) rejects hfull hrS _ hNTne
