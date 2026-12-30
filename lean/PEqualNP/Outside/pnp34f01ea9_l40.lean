import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l39
import PEqualNP.Outside.pnp34f01ea9_run2

/-! # L40: the h1 (xi = 0) branch interface — catalog entry

The split theorem's h1 branch supplies: A_NT = A_NF + u⊗v with xi = v·x = 0.
The closure engine is `OG.Run.degenerate_branch` (run2, 0-sorry): it needs
  - B(2,T) = B(2,F) + u'⊗δ  (the δ = B-side 2T direction),
  - A(2,T) x = A(2,F) x     (which holds because the NT update contributes
    u*(v·x) = u*xi = 0 when xi = 0 — r_2 = 0 kills only the a/b updates,
    the NT update u*v remains but its x-pairing vanishes),
  - ANF x ∈ span{A(2T) prefixes} (three-word span data),
  - three δ-pairing nonvanishing gates.
This brick packages the h1 entry as a catalog interface (hypotheses
documented; the instance supplies the δ gates and span data).  0-sorry. -/

namespace OG.LayeredL40

open OG.Run OG.Words OG.I1 OG.SpanTop OG.Degen

/-- The h1-branch closure interface (degenerate_branch with r=[2,1,0] shape). -/
theorem h1_closed
    (A B : L → Fin 3 → Fin 3 → ℚ)
    (x y : Fin 3 → ℚ)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0
      ↔ Acc w 2)
    (u v u' δ : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (hB : B (some 2, true) = B (some 2, false) + outerM u' δ)
    (hu2 : B (none, true) = B (none, false) + outerM u' v)
    (hxi : ∑ i, v i * x i = 0)
    (hAx : mv (A (some 2, true)) x = mv (A (some 2, false)) x)
    (g1 g2 g3 : Fin 3 → ℚ)
    (hg1 : g1 = runm A x (([(some 2, true)] : List L) ++ [NF]))
    (hg2 : g2 = runm A x ([(some 2, true)] ++ [(some 0, false)]))
    (hg3 : g3 = runm A x ([(some 2, true)] ++ [(some 1, false)]))
    (ha : mv (A (none, false)) x ∈ Submodule.span ℚ ({g1, g2, g3} : Finset (Fin 3 → ℚ)))
    (hν1 : ∑ j, δ j * runm B y [NF].reverse j ≠ 0)
    (hν2 : ∑ j, δ j * runm B y [(some 0, false)].reverse j ≠ 0)
    (hν3 : ∑ j, δ j * runm B y [(some 1, false)].reverse j ≠ 0) : False :=
  degenerate_branch A B x y P Q H u v u' δ hu hB hu2 hxi hAx
    g1 g2 g3 hg1 hg2 hg3 ha hν1 hν2 hν3

end OG.LayeredL40
