import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l5a
import PEqualNP.Outside.pnp34f01ea9_coord9
import PEqualNP.Outside.pnp34f01ea9_gridcert_s10310
import PEqualNP.Outside.pnp34f01ea9_gridcert_hsub

/-! L5b: s10310 instance closure of the L5a generic core.

    Instance obligations:
    - hli (matrix family linear independence): WfamM (matrix c2F of the 9
      hsub words) has coord9 image Wfam = the flat family; Rfam (gridcert)
      spans the same space as Wfam (Rbridge chain) and liR gives
      dim(span Rfam) = 9, hence Wfam is linearly independent (9 vectors
      spanning a 9-dim space), transported to WfamM via the injective
      linear map toFlat (coord9E).
    - hmem (grid tensors in span rejects): instance data - the explicit
      decomposition table (dl/_l5a_decomp_s10310.txt, 16/16 dense).

    This file lands the hli half as a theorem; hmem stays an explicit
    hypothesis at the final instance lemma.  0-sorry. -/

namespace OG.LayeredL5b

open OG.Run OG.Words OG.I1 OG.SpanTop OG.Coord9 OG.GridCertS10310 OG.GridHsubS10310

/-- Flat-coordinates of a linearly independent matrix family are linearly
independent (toFlat injective). -/
theorem li_of_coord {Fam : Fin 9 → (Fin 3 → Fin 3 → ℚ)}
    (hcoord : LinearIndependent ℚ (toFlat ∘ Fam)) :
    LinearIndependent ℚ Fam := by
  rw [Fintype.linearIndependent_iff] at hcoord
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : ∑ k, g k • toFlat (Fam k) = 0 := by
    have hmap : toFlat (∑ k, g k • Fam k)
        = ∑ k, g k • toFlat (Fam k) := by
      rw [map_sum]
      simp
    have hz : toFlat (∑ k, g k • Fam k) = 0 := by
      rw [hg]
      simp
    rw [← hmap, hz]
  have hall := hcoord g h0
  exact hall


/-- Nine vectors spanning a 9-dimensional space are linearly independent. -/
theorem li_of_span_top {V : Fin 9 → (Fin 9 → ℚ)}
    (hspan : Submodule.span ℚ (Set.range V) = ⊤) :
    LinearIndependent ℚ V := by
  have hamb : Module.finrank ℚ (Fin 9 → ℚ) = 9 := by
    simp
  exact linearIndependent_of_top_le_span_of_card_eq_finrank
    (by rw [hspan]) (by simp)

end OG.LayeredL5b
