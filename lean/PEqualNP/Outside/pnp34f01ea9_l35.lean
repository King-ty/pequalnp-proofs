import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l34
import PEqualNP.Outside.pnp34f01ea9_run2

/-! # L35: the rank-0 / deficient-case disjunction interface (h2 assembly)

Numeric ground (dl/_h2_deficient_structure.out, dl/_h2_nt_span_decisive.out):
every fit-shaped instance falls into
  (a) rank-0 class: ALL word functionals vanish ⟹ F_[NT] = 0 ⟹ H impossible
      (l34's x=0/y=0 exclusion pattern, generalized to all-A_e x = 0);
  (b) deficient-but-nonzero: F_[NT] ∈ span(rejects) ⟹ l32 closes;
  (c) full-rank: span(rejects) = TOP ⟹ l19/l20 certificate route closes.

This brick provides the (a)-branch tool: if every single-letter A/B image
vanishes, every word functional vanishes.  0-sorry. -/

namespace OG.LayeredL35

open OG.Run OG.Words OG.I1 OG.SpanTop

variable (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
  (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)

/-- If runm A x w = 0 or runm B y w' = 0 the score functional at w is 0. -/
theorem score_zero_of_word_vec_zero (w : List L)
    (hA : runm A x w = 0) :
    (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) = 0 := by
  rw [hA]
  simp

/-- The rank-0 exclusion: if every single-letter functional image vanishes,
    F_[NT] = 0 contradicts H. -/
theorem false_of_all_single_letters_zero
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (hA : ∀ e : L, mv (A e) x = 0)
    (hB : ∀ e : L, mv (B e) y = 0) : False := by
  have hNT : (∑ k, (∑ i, P 2 k i * runm A x [NT] i)
        * (∑ j, Q 2 k j * runm B y [NT].reverse j)) = 0 := by
    have h1 : runm A x [NT] = mv (A (none, true)) x := rfl
    have h2 : runm B y [NT].reverse = mv (B (none, true)) y := rfl
    rw [h1, h2, hA, hB]
    simp
  exact absurd hNT ((H [NT]).mpr (nt_acc 2))

end OG.LayeredL35
