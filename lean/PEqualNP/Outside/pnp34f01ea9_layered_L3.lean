import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_letterdiff

/-! Layered L3 brick: c2F double-sided letter-pair difference.

    With BOTH letter updates present (A t = A f + outerM wt st and
    B t = B f + outerM wB sB), the word functional pair

      c2F A B x y [e,t]  vs  c2F A B x y [e,f]

    (c2F w = outerM (runm A x w) (runm B y w.reverse); note [e,t].reverse
    = [t,e] puts the varied letter t FIRST on the B side, so on the B side
    the shared letter e composes OUTSIDE the varied letter) differs by the
    full FOUR-term expansion.  Numerically verified 200/200 random
    instances before compilation (fractional exact arithmetic, 2026-12-28):
    the earlier draft statement (an extra mv (A e) wrap on the A-side
    factors, B-side e/f order swapped, and gamma taken at mv (B e) y) was
    FALSIFIED and replaced by the true closed form below.  The pure cross
    tensor (xi * gamma) * outerM wt (mv (B e) wB) is the L4 target: still
    a pure rank-1 outer product of two vectors, with the B-side direction
    composed through the shared letter e (an orbit-composed direction,
    consistent with the generic-orbit generator machinery).

    0-sorry. -/

namespace OG.LayeredL3

open OG.Run OG.Words OG.I1 OG.SpanTop OG.WordDiff

/-! ### helper: the two-letter runm normalizations -/

theorem runm_two (A : L → Fin 3 → Fin 3 → ℚ) (x : Fin 3 → ℚ) (e1 e2 : L) :
    runm A x [e1, e2] = mv (A e2) (mv (A e1) x) := by
  rw [runm_cons A x e1 [e2], runm_cons A (mv (A e1) x) e2 []]
  rfl

theorem runm_two_rev (A : L → Fin 3 → Fin 3 → ℚ) (x : Fin 3 → ℚ) (e1 e2 : L) :
    runm A x ([e1, e2].reverse) = mv (A e1) (mv (A e2) x) := by
  have hr : [e1, e2].reverse = [e2, e1] := by simp
  rw [hr, runm_cons A x e2 [e1], runm_cons A (mv (A e2) x) e1 []]
  rfl

/-! ### core: full four-term difference of c2F at a letter pair -/

/-- **L3 (core brick, corrected closed form).**  Letter-pair difference of
the color-2 word functional: with the shared prefix letter `e` and the
varied pair `t`/`f` where BOTH sides carry rank-1 updates
(`A t = A f + outerM wt st`, `B t = B f + outerM wB sB`),
    c2F [e,t] − c2F [e,f]
      = ξ • outerM wt (mv (B e) (mv (B f) y))
        + γ • outerM (mv (A f) (mv (A e) x)) (mv (B e) wB)
        + (ξ * γ) • outerM wt (mv (B e) wB)
where ξ = ∑ j, st j * mv (A e) x j (A-side coefficient at the shared
start) and γ = ∑ j, sB j * y j (B-side coefficient at the plain start:
the varied letter acts INSIDE e on the B side, since [e,t].reverse =
[t,e] applies t first).  Numerically verified before formalization. -/
theorem c2F_word_diff_pair (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (wt st wB sB : Fin 3 → ℚ) (e t f : L) (ξ γ : ℚ)
    (hA : A t = A f + outerM wt st)
    (hB : B t = B f + outerM wB sB)
    (hξ : ∑ j, st j * mv (A e) x j = ξ)
    (hγ : ∑ j, sB j * y j = γ) :
    c2F A B x y [e, t] - c2F A B x y [e, f]
      = ξ • outerM wt (mv (B e) (mv (B f) y))
        + γ • outerM (mv (A f) (mv (A e) x)) (mv (B e) wB)
        + (ξ * γ) • outerM wt (mv (B e) wB) := by
  have hAT : mv (A t) (mv (A e) x)
      = mv (A f) (mv (A e) x) + ξ • wt := by
    rw [hA, mv_addM, mv_outer, hξ]
  have hBT : mv (B e) (mv (B t) y)
      = mv (B e) (mv (B f) y) + γ • mv (B e) wB := by
    have h2 : mv (B t) y = mv (B f) y + γ • wB := by
      rw [hB, mv_addM, mv_outer, hγ]
    rw [h2, mv_add, mv_smul]
  have hd : c2F A B x y [e, t] - c2F A B x y [e, f]
      = outerM (mv (A t) (mv (A e) x)) (mv (B e) (mv (B t) y))
        - outerM (mv (A f) (mv (A e) x)) (mv (B e) (mv (B f) y)) := by
    unfold c2F
    rw [runm_two A x e t, runm_two A x e f,
        runm_two_rev B y e t, runm_two_rev B y e f]
  rw [hd, hAT, hBT]
  exact outer_pair_diff (mv (A f) (mv (A e) x)) (mv (B e) (mv (B f) y))
    wt (mv (B e) wB) ξ γ

/-! ### corollary: extraction of the pure cross tensor into the span -/

/-- **L3 corollary (span form).** If both color-2 reject functionals of the
pair words [e,t], [e,f] lie in `span S`, ξ ≠ 0, γ ≠ 0, and the two mixed
tensors of the expansion lie in `span S`, then the PURE cross tensor
`outerM wt (mv (B e) wB)` lies in `span S` (via `smul_mem_span_inv`).
This is the brick L4 consumes: a pure outer product mined from the
letter-pair difference (B-side direction composed through e). -/
theorem c2F_cross_mem_span_pair (S : Finset (Fin 3 → Fin 3 → ℚ))
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (wt st wB sB : Fin 3 → ℚ) (e t f : L) (ξ γ : ℚ)
    (hA : A t = A f + outerM wt st)
    (hB : B t = B f + outerM wB sB)
    (hξ : ∑ j, st j * mv (A e) x j = ξ)
    (hγ : ∑ j, sB j * y j = γ)
    (hξ0 : ξ ≠ 0) (hγ0 : γ ≠ 0)
    (hF1 : c2F A B x y [e, t] ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hF0 : c2F A B x y [e, f] ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hP : outerM wt (mv (B e) (mv (B f) y))
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hQ : outerM (mv (A f) (mv (A e) x)) (mv (B e) wB)
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ))) :
    outerM wt (mv (B e) wB) ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := by
  have hdiff := c2F_word_diff_pair A B x y wt st wB sB e t f ξ γ hA hB hξ hγ
  have hmem : c2F A B x y [e, t] - c2F A B x y [e, f]
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := Submodule.sub_mem _ hF1 hF0
  rw [hdiff] at hmem
  have h3 : (ξ * γ) • outerM wt (mv (B e) wB)
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) :=
    span_sub2 hmem (Submodule.smul_mem _ _ hP) (Submodule.smul_mem _ _ hQ)
  exact smul_mem_span_inv _ (mul_ne_zero hξ0 hγ0) h3

/-! ### singleton instance: pure single-term difference with a SHARED B side

    When only the A letter carries the update (B t = B f), the B factors
    agree (both equal mv (B e) (mv (B f) y), since on the B side e composes
    outside the varied letter), so the difference IS pure:
    c2F [e,t] − c2F [e,f]
      = (∑ j, st j * mv (A e) x j) • outerM wt (mv (B e) (mv (B f) y)).
    Numerically verified. -/
theorem c2F_word_diff_Aonly (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (wt st : Fin 3 → ℚ) (e t f : L)
    (hA : A t = A f + outerM wt st)
    (hB : B t = B f) :
    c2F A B x y [e, t] - c2F A B x y [e, f]
      = (∑ j, st j * mv (A e) x j) • outerM wt (mv (B e) (mv (B f) y)) := by
  have hBT : mv (B e) (mv (B t) y) = mv (B e) (mv (B f) y) := by rw [hB]
  have hAT : mv (A t) (mv (A e) x)
      = mv (A f) (mv (A e) x) + (∑ j, st j * mv (A e) x j) • wt := by
    rw [hA, mv_addM, mv_outer]
  have hd : c2F A B x y [e, t] - c2F A B x y [e, f]
      = outerM (mv (A t) (mv (A e) x)) (mv (B e) (mv (B t) y))
        - outerM (mv (A f) (mv (A e) x)) (mv (B e) (mv (B f) y)) := by
    unfold c2F
    rw [runm_two A x e t, runm_two A x e f,
        runm_two_rev B y e t, runm_two_rev B y e f]
  have hp := outer_pair_diff (mv (A f) (mv (A e) x)) (mv (B e) (mv (B f) y))
    wt 0 (∑ j, st j * mv (A e) x j) 0
  simp only [zero_smul, mul_zero, add_zero] at hp
  rw [hd, hBT, hAT]
  exact hp

end OG.LayeredL3
