import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_rejects10
set_option maxHeartbeats 2000000

/-! # L14: the 11-word generic carrier set (rejects9 + [NT,1F] + [NT,0F])

Numeric recon (2026-12-30, dl/_l14_probe_notes.md): the 12-scalar gates
(ξ, b0x, b1x, ν, d0y, d1y and all six second-order pairings) do NOT imply
span(rejects9) = TOP — ~7.5% of random 12-gate-nonzero instances have
rejects9 rank 7.  Adding the two legal colour-2 reject words [NT,1F] and
[NT,0F] drops the failure rate to ~0.3%.  So the generic main line runs on
per-instance determinant certificates over the 11-word family; this brick
packages the 11-word set and its word-provenance (`rejects11_hsub`), so
`generic_branch_of_span_top` can consume it verbatim once the instance
supplies span-TOP.  0-sorry. -/

namespace OG.SpanTop

open OG.Run OG.Words OG.I1 OG.Degen

/-- The 10-word set plus the second repair word `[NT, (some 0, false)]`. -/
def rejects11 (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) :
    Finset (Fin 3 → Fin 3 → ℚ) :=
  insert (c2F A B x y [NT, (some 0, false)]) (rejects10 A B x y)

theorem rejects10_subset_rejects11 (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) :
    rejects10 A B x y ⊆ rejects11 A B x y :=
  Finset.subset_insert _ _

theorem rejects9_subset_rejects11 (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) :
    rejects9 A B x y ⊆ rejects11 A B x y := by
  intro z hz
  exact Finset.mem_of_subset (rejects10_subset_rejects11 A B x y)
    (rejects9_subset_rejects10 A B x y hz)

/-- Every element of the 11-word set still comes from a colour-2-rejected word. -/
theorem rejects11_hsub (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (r : Fin 3 → Fin 3 → ℚ) (hr : r ∈ rejects11 A B x y) :
    ∃ w : List L, ¬ Acc w 2 ∧ r = c2F A B x y w := by
  unfold rejects11 at hr
  simp only [Finset.mem_insert] at hr
  rcases hr with rfl | hr
  · refine ⟨[NT, (some 0, false)], ?_, rfl⟩
    intro hacc
    have h1 : ((some 0, false) : L).2 = false := rfl
    have h2 : ((some 0, false) : L).1 = some 0 := rfl
    rcases hacc (some 0, false) (List.mem_cons_of_mem _ List.mem_cons_self) with h | h
    · rw [h1] at h; simp at h
    · rw [h2] at h; simp at h
  · exact rejects10_hsub A B x y r hr

/-- span-TOP lifts along the carrier-chain enlargement (11 → 10 reverse: the
    larger 11-word set spans TOP only trivially; the useful direction is
    rejects9 ⊆ rejects11, packaged below). -/
theorem span_top_of_span_top_rejects11_of_rejects10 (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (h10 : Submodule.span ℚ (↑(rejects10 A B x y) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤) :
    Submodule.span ℚ (↑(rejects11 A B x y) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  span_top_of_span_subset (rejects10_subset_rejects11 A B x y) h10

end OG.SpanTop
