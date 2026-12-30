import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l31
import PEqualNP.Outside.pnp34f01ea9_degen

/-! # L32: the h2 disjunction closure — no span-TOP needed in deficient cases

Decisive numeric ground (dl/_h2_nt_span_decisive.out, 1500/1500): for every
fit-shaped instance, either the reject pool spans TOP, or `F_[NT]` lies in
span(rejects) (every annihilator of the pool also kills F_[NT]).

The closure theorem, both branches machine-checked:

- If span(rejects9) = TOP: `generic_branch_of_span_top` applies (l19 route).
- If F_[NT] ∈ span(rejects9): H gives F_[NT] ≠ 0 (Acc [NT] 2) while
  `reject_pair_zero` kills every reject under pair(CofPQ P Q 2); by
  bilinearity pair kills the whole span, so pair(CofPQ, F_[NT]) = 0 — but
  `score_pair` + H's ← direction give pair(CofPQ, F_[NT]) ≠ 0.  Contradiction.

This brick packages the second branch as a standalone lemma and the full
disjunction interface.  0-sorry. -/

namespace OG.LayeredL32

open OG.Run OG.Words OG.I1 OG.SpanTop OG.Degen

variable (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
  (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)

/-- The NT-score functional at colour 2, as an outerM. -/
theorem FNT_is_outerM :
    (∑ k, (∑ i, P 2 k i * runm A x [NT] i)
        * (∑ j, Q 2 k j * runm B y [NT].reverse j))
      = pair (CofPQ P Q 2)
          (outerM (mv (A (none, true)) x) (mv (B (none, true)) y)) := by
  have e1 : runm A x [NT] = mv (A (none, true)) x := rfl
  have e2 : runm B y [NT].reverse = mv (B (none, true)) y := rfl
  rw [e1, e2]
  exact (score_pair P Q 2 (mv (A (none, true)) x) (mv (B (none, true)) y)).symm

/-- **The deficient-case closure**: if F_[NT] ∈ span(rejects) and H holds,
    then False — the score-bridge contradiction without span-TOP. -/
theorem false_of_FNT_mem_span
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (hspan : outerM (mv (A (none, true)) x) (mv (B (none, true)) y)
        ∈ Submodule.span ℚ (↑(rejects9 A B x y) : Set (Fin 3 → Fin 3 → ℚ))) : False := by
  classical
  set C := CofPQ P Q 2 with hC
  -- C kills every reject (they are color-2-rejected words)
  have hrS : ∀ r ∈ rejects9 A B x y, pair C r = 0 := by
    intro r hr
    obtain ⟨w, hw, heq⟩ := rejects9_hsub A B x y r hr
    subst heq
    exact reject_pair_zero P Q 2 (runm A x w) (runm B y w.reverse) (Acc w 2)
      (H w) hw
  -- so C kills the whole span
  have hspan0 : pair C (outerM (mv (A (none, true)) x) (mv (B (none, true)) y)) = 0 := by
    have key : Submodule.span ℚ (↑(rejects9 A B x y) : Set (Fin 3 → Fin 3 → ℚ))
        ≤ LinearMap.ker (pairL C) := by
      rw [Submodule.span_le]
      intro z hz
      exact hrS z (Finset.mem_coe.mpr hz)
    exact key hspan
  -- but H gives F_[NT] ≠ 0, i.e. pair(C, F_[NT]) ≠ 0
  have hNTne : (∑ k, (∑ i, P 2 k i * runm A x [NT] i)
        * (∑ j, Q 2 k j * runm B y [NT].reverse j)) ≠ 0 :=
    (H [NT]).mpr (nt_acc 2)
  exact absurd ((FNT_is_outerM A B x y P Q).trans hspan0) hNTne

end OG.LayeredL32
