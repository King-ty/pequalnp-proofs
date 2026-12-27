import Mathlib
import PEqualNP.Outside.pnp34f01ea9_layered_L3

/-! L4 brick A: reverse extractions from the c2F letter-pair difference.

    The L3 corollary extracts the PURE cross tensor when both mixed terms are
    known.  The vanishing-coefficient case splits (the design doc's
    "denominator-vanishing case splits") need the two REVERSE directions:
      - cross + xi-term known  =>  gamma-term extractable (gamma != 0)
      - cross + gamma-term known  =>  xi-term extractable (xi != 0)
    Pure span algebra over the L3 four-term expansion.  0-sorry. -/

namespace OG.LayeredL4

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL3

variable {S : Finset (Fin 3 → Fin 3 → ℚ)}

/-- Reverse extraction 1: if both pair functionals, the ξ-term and the pure
    cross tensor lie in `span S` and γ ≠ 0, then the γ-term
    `outerM (mv (A f) (mv (A e) x)) (mv (B e) wB)` lies in `span S`. -/
theorem c2F_extract_gamma_term
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (wt st wB sB : Fin 3 → ℚ) (e t f : L) (ξ γ : ℚ)
    (hA : A t = A f + outerM wt st)
    (hB : B t = B f + outerM wB sB)
    (hξ : ∑ j, st j * mv (A e) x j = ξ)
    (hγ : ∑ j, sB j * y j = γ)
    (hξ0 : ξ ≠ 0) (hγ0 : γ ≠ 0)
    (hF1 : c2F A B x y [e, t] ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hF0 : c2F A B x y [e, f] ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hX : outerM wt (mv (B e) (mv (B f) y))
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hR : outerM wt (mv (B e) wB)
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ))) :
    outerM (mv (A f) (mv (A e) x)) (mv (B e) wB)
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := by
  have hdiff := c2F_word_diff_pair A B x y wt st wB sB e t f ξ γ hA hB hξ hγ
  have hmem : c2F A B x y [e, t] - c2F A B x y [e, f]
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := Submodule.sub_mem _ hF1 hF0
  rw [hdiff] at hmem
  have hP : ξ • outerM wt (mv (B e) (mv (B f) y))
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := Submodule.smul_mem _ _ hX
  have hK : (ξ * γ) • outerM wt (mv (B e) wB)
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := Submodule.smul_mem _ _ hR
  -- subtract the two known terms; the remainder is the γ-term (sign absorbed by span closure)
  have hsub1 : c2F A B x y [e, t] - c2F A B x y [e, f]
      - ξ • outerM wt (mv (B e) (mv (B f) y))
      - (ξ * γ) • outerM wt (mv (B e) wB)
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := by
    have h1 : c2F A B x y [e, t] - c2F A B x y [e, f]
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := Submodule.sub_mem _ hF1 hF0
    have h2 := Submodule.sub_mem _ h1 hP
    exact Submodule.sub_mem _ h2 hK
  -- rewrite the remainder via the L3 identity: it equals γ • (γ-term)
  have hcalc : c2F A B x y [e, t] - c2F A B x y [e, f]
      - ξ • outerM wt (mv (B e) (mv (B f) y))
      - (ξ * γ) • outerM wt (mv (B e) wB)
      = γ • outerM (mv (A f) (mv (A e) x)) (mv (B e) wB) := by
    rw [hdiff]; ring
  rw [hcalc] at hsub1
  exact smul_mem_span_inv _ hγ0 hsub1

/-- Reverse extraction 2 (symmetric): if both pair functionals, the γ-term
    and the pure cross tensor lie in `span S` and ξ ≠ 0, then the ξ-term
    `outerM wt (mv (B e) (mv (B f) y))` lies in `span S`. -/
theorem c2F_extract_xi_term
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (wt st wB sB : Fin 3 → ℚ) (e t f : L) (ξ γ : ℚ)
    (hA : A t = A f + outerM wt st)
    (hB : B t = B f + outerM wB sB)
    (hξ : ∑ j, st j * mv (A e) x j = ξ)
    (hγ : ∑ j, sB j * y j = γ)
    (hξ0 : ξ ≠ 0) (hγ0 : γ ≠ 0)
    (hF1 : c2F A B x y [e, t] ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hF0 : c2F A B x y [e, f] ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hQ : outerM (mv (A f) (mv (A e) x)) (mv (B e) wB)
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)))
    (hR : outerM wt (mv (B e) wB)
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ))) :
    outerM wt (mv (B e) (mv (B f) y))
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := by
  have hdiff := c2F_word_diff_pair A B x y wt st wB sB e t f ξ γ hA hB hξ hγ
  have hmem : c2F A B x y [e, t] - c2F A B x y [e, f]
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := Submodule.sub_mem _ hF1 hF0
  rw [hdiff] at hmem
  have hQ' : γ • outerM (mv (A f) (mv (A e) x)) (mv (B e) wB)
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := Submodule.smul_mem _ _ hQ
  have hK : (ξ * γ) • outerM wt (mv (B e) wB)
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := Submodule.smul_mem _ _ hR
  -- subtract the two known terms; the remainder is the ξ-term
  have hsub1 : c2F A B x y [e, t] - c2F A B x y [e, f]
      - γ • outerM (mv (A f) (mv (A e) x)) (mv (B e) wB)
      - (ξ * γ) • outerM wt (mv (B e) wB)
      ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := by
    have h1 : c2F A B x y [e, t] - c2F A B x y [e, f]
        ∈ Submodule.span ℚ (↑S : Set (Fin 3 → Fin 3 → ℚ)) := Submodule.sub_mem _ hF1 hF0
    have h2 := Submodule.sub_mem _ h1 hQ'
    exact Submodule.sub_mem _ h2 hK
  -- rewrite the remainder via the L3 identity: it equals ξ • (ξ-term)
  have hcalc : c2F A B x y [e, t] - c2F A B x y [e, f]
      - γ • outerM (mv (A f) (mv (A e) x)) (mv (B e) wB)
      - (ξ * γ) • outerM wt (mv (B e) wB)
      = ξ • outerM wt (mv (B e) (mv (B f) y)) := by
    rw [hdiff]; ring
  rw [hcalc] at hsub1
  exact smul_mem_span_inv _ hξ0 hsub1

end OG.LayeredL4
