import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l9
import PEqualNP.Outside.pnp34f01ea9_worddiff

/-! # L10: generic suffix-difference at the c2F level

Mechanism verified numerically (dl/_l10_final4.out): with A-side NT update
u⊗v and B-side NT update up⊗vp, the two-letter word functional difference
c2F [e, NT] - c2F [e, NF] decomposes (outer_quad_diff) into
  outerM (xi_e • mv (A e) u) (B e (B NT y))
  + outerM (A e x) (nu • mv (B e) up)
  + cross term (xi_e * nu) • outerM (mv (A e) u) (mv (B e) up)
with xi_e = v·(A e x), nu = vp·y — ALL terms are orbit-direction forms
consumed by the l9 span-TOP engine. -/

namespace OG.LayeredL10

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GenericOrbit OG.WordDiff Matrix

variable (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
  (u v up vp : Fin 3 → ℚ)

set_option maxRecDepth 8000 in
/-- Full quadrilateral decomposition of the suffix difference. -/
theorem c2F_suffix_diff (e : L)
    (hA : A (none, true) = A (none, false) + OG.I1.outerM u v)
    (hB : B (none, true) = B (none, false) + OG.I1.outerM up vp) :
    c2F A B x y [e, (none, true)] - c2F A B x y [e, (none, false)]
      = (∑ j, v j * (mv (A e) x) j) •
          OG.I1.outerM u (mv (B e) (mv (B (none, false)) y))
        + (∑ j, vp j * y j) •
          OG.I1.outerM (mv (A (none, false)) (mv (A e) x)) (mv (B e) up)
        + ((∑ j, v j * (mv (A e) x) j) * (∑ j, vp j * y j)) •
          OG.I1.outerM u (mv (B e) up) := by
  have hA1 : runm A x [e, (none, true)] = mv (A (none, true)) (mv (A e) x) := by
    simp [runm_two]
  have hA2 : runm A x [e, (none, false)] = mv (A (none, false)) (mv (A e) x) := by
    simp [runm_two]
  have hB1 : runm B y ([(e : L), (none, true)].reverse)
      = mv (B e) (mv (B (none, true)) y) := by
    simp [runm_two, List.reverse_cons]
  have hB2 : runm B y ([(e : L), (none, false)].reverse)
      = mv (B e) (mv (B (none, false)) y) := by
    simp [runm_two, List.reverse_cons]
  have h1 : c2F A B x y [e, (none, true)]
      = OG.I1.outerM (mv (A (none, true)) (mv (A e) x)) (mv (B e) (mv (B (none, true)) y)) := by
    simp only [c2F]; rw [hA1, hB1]
  have h2 : c2F A B x y [e, (none, false)]
      = OG.I1.outerM (mv (A (none, false)) (mv (A e) x)) (mv (B e) (mv (B (none, false)) y)) := by
    simp only [c2F]; rw [hA2, hB2]
  rw [h1, h2, hA, hB]
  -- mv (α + u⊗v) z = mv α z + (v·z) • u  (mv_addM + mv_outer)
  -- so LHS = outer_pair_diff with s := mv (A e) u, t := mv (B e) up
  have hmvA : mv (A (none, false) + OG.I1.outerM u v) (mv (A e) x)
      = mv (A (none, false)) (mv (A e) x)
        + (∑ j, v j * (mv (A e) x) j) • u := by
    rw [mv_addM, mv_outer]
  have hmvB : mv (B (none, false) + OG.I1.outerM up vp) y
      = mv (B (none, false)) y + (∑ j, vp j * y j) • up := by
    rw [mv_addM, mv_outer]
  have hmvadd : ∀ (M : Fin 3 → Fin 3 → ℚ) (a b : Fin 3 → ℚ),
      mv M (a + b) = mv M a + mv M b := by
    intro M a b
    funext k
    simp only [mv, Pi.add_apply]
    have h := fun (j : Fin 3) => mul_add (M k j) (a j) (b j)
    simp only [show (∑ x, M k x * (a x + b x)) = ∑ x, (M k x * a x + M k x * b x) from
      Finset.sum_congr rfl (fun j _ => by rw [h j]), Finset.sum_add_distrib]
  have hmvsmul : ∀ (M : Fin 3 → Fin 3 → ℚ) (c : ℚ) (a : Fin 3 → ℚ),
      mv M (c • a) = c • mv M a := by
    intro M c a
    funext k
    simp only [mv, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [hmvA, hmvB]
  simp only [hmvadd, hmvsmul]
  -- After splitting both mv (B e) (· + ·) nests, the statement is
  -- outer_pair_diff with α = mv (A NF) (mv (A e) x), β = mv (B e) (B NF y),
  -- s = u, t = mv (B e) up, c = ξ, d = ν.
  exact OG.SpanTop.outer_pair_diff (mv (A (none, false)) (mv (A e) x))
    (mv (B e) (mv (B (none, false)) y))
    u (mv (B e) up) (∑ j, v j * (mv (A e) x) j) (∑ j, vp j * y j)

end OG.LayeredL10
