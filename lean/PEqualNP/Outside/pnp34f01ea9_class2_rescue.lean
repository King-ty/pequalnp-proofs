import Mathlib
import PEqualNP.Outside.pnp34f01ea9_abside_gen

/-! # Class-ii A-side rescue (h1=0 pocket): degenerate letter span, exact shape

When b0x = b1x = 0 and h1 = 0 (with xi ≠ 0 from the h2 gate), the A letter
span degenerates: oneF = zeroF = ANFx and zeroT = oneT, so only two
independent directions survive (ANFx and xi • u).  The probe
`dl/_h2_class2_h1pocket_probe.py` (real mA/mB model, 40/40 seeds, grid
rank = 9) confirms the grid stays full rank — the class-ii rescue needs the
B side TOP plus these two A directions only.

Landed here, 0-sorry:

  aside_degenerate_letter_span: span(letters) = span {ANFx, xi • u}.

Both inclusions proven directly (each letter unfolds to a combination of
ANFx and xi•u; conversely ANFx = NF and xi•u = NT - NF).
-/

namespace OG.Abside

open Membership

variable (p : APar)

/-- Degenerate direction: every A letter lies in span {p.ANFx, p.xi • p.u}
    when p.b0x = 0, p.b1x = 0, p.h1 = 0. -/
theorem degenerate_letter_mem
    (hb0x : p.b0x = 0) (hb1x : p.b1x = 0) (hh1 : p.h1 = 0) :
    ∀ L ∈ p.letters, L ∈ Submodule.span ℚ ({p.ANFx, p.xi • p.u} : Set (Fin 3 → ℚ)) := by
  have hNF : p.NF ∈ Submodule.span ℚ ({p.ANFx, p.xi • p.u} : Set (Fin 3 → ℚ)) := by
    show APar.NF p ∈ _
    rw [show APar.NF p = p.ANFx from rfl]
    exact Submodule.subset_span (by simp)
  have hu : p.xi • p.u ∈ Submodule.span ℚ ({p.ANFx, p.xi • p.u} : Set (Fin 3 → ℚ)) := Submodule.subset_span (by simp)
  have hNT : p.NT ∈ Submodule.span ℚ ({p.ANFx, p.xi • p.u} : Set (Fin 3 → ℚ)) := by
    show APar.NT p ∈ _
    rw [APar.NT_def p]
    exact Submodule.add_mem _ hNF hu
  have honeF : p.oneF ∈ Submodule.span ℚ ({p.ANFx, p.xi • p.u} : Set (Fin 3 → ℚ)) := by
    show APar.oneF p ∈ _
    rw [APar.oneF_def p, hb0x, zero_smul, add_zero]
    exact hNF
  have honeT : p.oneT ∈ Submodule.span ℚ ({p.ANFx, p.xi • p.u} : Set (Fin 3 → ℚ)) := by
    show APar.oneT p ∈ _
    rw [APar.oneT_def p, APar.beta, hb0x]
    have : (p.xi + p.h0 * 0) • p.u = p.xi • p.u := by simp
    rw [this]
    exact Submodule.add_mem _ honeF hu
  have hzeroF : p.zeroF ∈ Submodule.span ℚ ({p.ANFx, p.xi • p.u} : Set (Fin 3 → ℚ)) := by
    show APar.zeroF p ∈ _
    rw [APar.zeroF_def p, hb1x, zero_smul, add_zero]
    exact honeF
  have hzeroT : p.zeroT ∈ Submodule.span ℚ ({p.ANFx, p.xi • p.u} : Set (Fin 3 → ℚ)) := by
    show APar.zeroT p ∈ _
    rw [APar.zeroT_def p, APar.beta, hb0x]
    have hxi : (p.xi + p.h0 * 0) • p.u = p.xi • p.u := by simp
    rw [hxi, hh1]
    simp only [zero_mul, zero_smul, add_zero]
    exact Submodule.add_mem _ hzeroF hu
  intro L hL
  rw [APar.letters] at hL
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hNF
  · exact hNT
  · exact honeF
  · exact honeT
  · exact hzeroF
  · exact hzeroT

/-- **aside_degenerate_letter_span** (class-ii pocket): with p.b0x = 0,
    p.b1x = 0, p.h1 = 0, the A letter span is exactly
    span {p.ANFx, p.xi • p.u}. -/
theorem aside_degenerate_letter_span
    (hb0x : p.b0x = 0) (hb1x : p.b1x = 0) (hh1 : p.h1 = 0) :
    Submodule.span ℚ p.letters
      = Submodule.span ℚ ({p.ANFx, p.xi • p.u} : Set (Fin 3 → ℚ)) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.2 ?_
    intro x hx
    exact degenerate_letter_mem p hb0x hb1x hh1 x hx
  · refine Submodule.span_le.2 ?_
    rintro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · -- ANFx = NF, a letter
      show APar.NF p ∈ _
      exact mem_NF
    · -- xi • u = NT - NF, difference of two letters
      have hd : APar.NT p - APar.NF p ∈ Submodule.span ℚ p.letters :=
        Submodule.sub_mem _ (mem_NT) (mem_NF)
      have : APar.NT p - APar.NF p = p.xi • p.u := by
        rw [APar.NT_def p]
        abel
      rw [← this]
      exact hd

end OG.Abside
