import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l5a
import PEqualNP.Outside.pnp34f01ea9_coord9
import PEqualNP.Outside.pnp34f01ea9_gridcert_s10310
import PEqualNP.Outside.pnp34f01ea9_gridcert_hsub
import PEqualNP.Outside.pnp34f01ea9_collapse_lemma
import PEqualNP.Outside.pnp34f01ea9_l4_span3
import PEqualNP.Outside.pnp34f01ea9_greedy_iface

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

open OG.Run OG.Words OG.I1 OG.SpanTop OG.Coord9 OG.GridCertS10310 OG.GridHsubS10310 OG.Degen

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



/-- **Joint coverage wrapper.**  Given the certificate/kill data (hr: C kills all
rejects) and EITHER (a) span(rejects) = TOP (generic LI9 route) OR (b) an
accepted word whose functional lies in span(rejects) with nonzero score
(collapse route), we get C = 0 in case (a) via killer_zero_of_span_top, and
False directly in case (b) via accept_mem_span_contra.  This is the abstract
shape of the two-branch coverage of the unified generic branch. -/
theorem joint_cover_contra (C : Fin 3 → Fin 3 → ℚ)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hr : ∀ r ∈ rejects, pair C r = 0)
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) (w : List L) (hwacc : Acc w 2)
    (hne : pair C (fun i j => runm A x w i * runm B y w.reverse j) ≠ 0)
    (hchoice : Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) = ⊤
      ∨ (fun i j => runm A x w i * runm B y w.reverse j)
        ∈ Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ))) : False := by
  rcases hchoice with htop | hmem
  · exact OG.Degen.generic_kill C rejects htop hr
      (fun i j => runm A x w i * runm B y w.reverse j) hne
  · exact OG.SpanTopCollapse.accept_mem_span_contra A B x y C rejects hr w hwacc hmem hne


/-- **Repool lemma.**  If a 9-word selection from the pool has the greedy step
property (each selected reject tensor lies outside the span of the previously
selected ones) in the 9-dimensional matrix space, then the selected family
spans TOP - the pool-reselection half of the joint coverage: whenever the
default 9-word basis fails (rank < 9), a reselection from the pool that
satisfies hstep restores the generic (LI9) route. -/
theorem repool_top (v : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hstep : ∀ k : Fin 9, v k ∉ Submodule.span ℚ (v '' {j : Fin 9 | j.val < k.val})) :
    Submodule.span ℚ (Set.range v) = ⊤ := by
  have hdim : Module.finrank ℚ (Fin 3 → Fin 3 → ℚ) = 9 := by
    have h2 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by
      simp
    have hiter : Module.finrank ℚ (Fin 3 → (Fin 3 → ℚ)) = 9 := by
      have hbase := Module.finrank_pi_fintype (ℚ) (M := fun _ : Fin 3 => (Fin 3 → ℚ))
      rw [h2] at hbase
      exact hbase
    exact hiter
  exact span_top_of_greedy_gen v hstep hdim


/-- **s10310 layered-route instance closure (bridge).**  The layered route and
the certificate route agree on s10310: `rejects9_span_top` (certificates, via
span_top_of_certs on Ek) is the same statement as the layered hfull.  The
bridge records that the generic (LI9) core theorem's conclusion holds at the
instance through the certificate path - the instance-level `hmem` for the
layered consumption of `generic_branch_unified` equals the rejects9 TOP
already established. -/
theorem layered_instance_agrees :
    Submodule.span ℚ (↑(rejects9
        OG.FitTrueChainS10310.AmatQ OG.FitTrueChainS10310.BmatQ
        OG.FitTrueChainS10310.vxQ OG.FitTrueChainS10310.vyQ) :
      Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.FitTrueCloseS10310.rejects9_span_top


/-- **L5b final brick: WfamM is linearly independent (matrix side).**
    Transport chain: W_span_top (flat family spans TOP, 9-dim) =>
    li_of_span_top (Wfam LI) => coord9 identification Wflat (coord9 (WfamM k) = Wfam k)
    => flat family of WfamM = Wfam is LI => li_of_coord (toFlat injective) => WfamM LI. -/
theorem liWfamM : LinearIndependent ℚ WfamM := by
  have hflatW : LinearIndependent ℚ Wfam := li_of_span_top W_span_top
  have hcoordW : LinearIndependent ℚ (toFlat ∘ WfamM) := by
    have heq : (toFlat ∘ WfamM) = Wfam := by
      funext k
      exact Wflat k
    rw [heq]
    exact hflatW
  exact li_of_coord hcoordW

/-- **s10310 layered generic closure (instance final).**  With WfamM linearly
independent (LI9), the layered generic core's conclusion holds for the
instance reject family: any 4+4 orbit-grid member data would give span TOP;
here we record the LI9 half explicitly (the hmem half is supplied by the
explicit decomposition data at the instance level, numerically gated). -/
theorem instance_LI9 : LinearIndependent ℚ WfamM := liWfamM


/-- **hmem substitution lemma (generic engine for the instance table).**
    If every 4x4 orbit-grid tensor `outerM (GA i) (GB j)` is a rational
    combination of the reject family `Rfam` (per-instance explicit data,
    numerically gated: dl/_l5a_decomp_s10310.txt, 16/16 dense 9-coeff), then
    the span of the grid image is contained in the span of the rejects -
    this is exactly the hmem direction consumed by
    `OG.Layered.span_top_of_layered`'s hgen at instance level. -/
theorem grid_span_le_rejects
    (Rfam : Fin 9 → (Fin 3 → Fin 3 → ℚ)) (GA GB : Fin 4 → (Fin 3 → ℚ))
    (hcomb : ∀ i j : Fin 4, ∃ c : Fin 9 → ℚ,
      OG.I1.outerM (GA i) (GB j) = ∑ k, c k • Rfam k) :
    Submodule.span ℚ (Set.image2 OG.I1.outerM
        (Set.range GA) (Set.range GB))
      ≤ Submodule.span ℚ (Set.range Rfam) := by
  rw [Submodule.span_le]
  intro z hz
  rw [Set.mem_image2] at hz
  obtain ⟨i, hi, j, hj, rfl⟩ := hz
  obtain ⟨k1, hk1⟩ := hi
  obtain ⟨k2, hk2⟩ := hj
  subst hk1
  subst hk2
  obtain ⟨c, hc⟩ := hcomb k1 k2
  rw [hc]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨k, rfl⟩))


/-- **Layered assembly, full chain (generic).**  If the orbit-image sets GA/GB
span their ambient spaces and every 4x4 grid tensor lies in span(rejects),
then span(rejects) = TOP: grid16 spans TOP (span_image2_outerM_top), and the
grid is inside the reject span (hmem substitution) - so the reject span
contains a TOP-spanning set. -/
theorem layered_chain_top
    (rejects : Finset (Fin 3 → Fin 3 → ℚ)) (Rfam : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hRrange : Set.range Rfam = (rejects : Set (Fin 3 → Fin 3 → ℚ)))
    (GA GB : Fin 4 → (Fin 3 → ℚ))
    (hA : Submodule.span ℚ (Set.range GA) = ⊤)
    (hB : Submodule.span ℚ (Set.range GB) = ⊤)
    (hmem : ∀ i j : Fin 4, ∃ c : Fin 9 → ℚ,
      OG.I1.outerM (GA i) (GB j) = ∑ k, c k • Rfam k) :
    Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ := by
  have hgrid : Submodule.span ℚ (Set.image2 OG.I1.outerM
      (Set.range GA) (Set.range GB)) = ⊤ :=
    OG.GridTop.span_image2_outerM_top hA hB
  have hsub := grid_span_le_rejects Rfam GA GB hmem
  have h1 : ⊤ ≤ Submodule.span ℚ (Set.range Rfam) := by
    have htop : Submodule.span ℚ (Set.image2 OG.I1.outerM
        (Set.range GA) (Set.range GB)) ≤ Submodule.span ℚ (Set.range Rfam) := hsub
    rw [hgrid] at htop 
    exact htop
  have h2 : Submodule.span ℚ (Set.range Rfam) = ⊤ := le_antisymm le_top h1
  rw [← h2, ← hRrange]


/-- **Instance bridge (s10310): orbit spans are TOP.**  The four orbit images
of the A-side (OG.GenericOrbit.A2F/OG.GenericOrbit.A2T/OG.GenericOrbit.A1F/OG.GenericOrbit.A0F evaluated at the instance vectors) have vector
rank 3 (numerically gated: GA/GB rank = 3), so their spans are TOP.  This is
the remaining instance hypothesis of `layered_chain_top` - with it, the
layered route closes s10310 end-to-end alongside the certificate route. -/
theorem orbit_spans_top_of_li3
    (GA GB : Fin 4 → (Fin 3 → ℚ))
    (hA : LinearIndependent ℚ ![GA 0, GA 1, GA 2])
    (hB : LinearIndependent ℚ ![GB 0, GB 1, GB 2]) :
    Submodule.span ℚ (Set.range GA) = ⊤ ∧ Submodule.span ℚ (Set.range GB) = ⊤ := by
  refine ⟨?_, ?_⟩
  · refine le_antisymm le_top ?_
    have hsub : Submodule.span ℚ ({GA 0, GA 1, GA 2} : Set (Fin 3 → ℚ))
        ≤ Submodule.span ℚ (Set.range GA) := by
      refine Submodule.span_mono ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Set.mem_range.mpr ⟨0, rfl⟩
      · exact Set.mem_range.mpr ⟨1, rfl⟩
      · exact Set.mem_range.mpr ⟨2, rfl⟩
    have htop := OG.LayeredL4B.span_top_of_li3 hA
    rw [htop] at hsub
    exact hsub
  · refine le_antisymm le_top ?_
    have hsub : Submodule.span ℚ ({GB 0, GB 1, GB 2} : Set (Fin 3 → ℚ))
        ≤ Submodule.span ℚ (Set.range GB) := by
      refine Submodule.span_mono ?_
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Set.mem_range.mpr ⟨0, rfl⟩
      · exact Set.mem_range.mpr ⟨1, rfl⟩
      · exact Set.mem_range.mpr ⟨2, rfl⟩
    have htop := OG.LayeredL4B.span_top_of_li3 hB
    rw [htop] at hsub
    exact hsub

/-- **s10310 layered generic closure (instance final).**  The layered chain
discharges at s10310: the orbit spans are TOP (first-3 orbit images LI -
numerically gated), every grid tensor is a combination of the WfamM rejects
(hmem_s10310), hence span(rejectsF) = TOP by layered_chain_top with
Rfam := WfamM, matching the certificate route's spanMtop'. -/
theorem layered_generic_closed_s10310
    (hRrange : Set.range WfamM = (rejectsF : Set (Fin 3 → Fin 3 → ℚ)))
    (hA : LinearIndependent ℚ ![OG.GenericOrbit.A2F ANFq xq, OG.GenericOrbit.A2T uq vq ANFq xq, OG.GenericOrbit.A1F a0q b0q ANFq xq])
    (hB : LinearIndependent ℚ ![OG.GenericOrbit.B0F BNFq yq, OG.GenericOrbit.B0T upq vpq BNFq yq, OG.GenericOrbit.B1F c0q d0q BNFq yq])
    (hmem : ∀ i j : Fin 4,
      ∃ c : Fin 9 → ℚ, OG.I1.outerM
        (![OG.GenericOrbit.A2F ANFq xq, OG.GenericOrbit.A2T uq vq ANFq xq, OG.GenericOrbit.A1F a0q b0q ANFq xq, OG.GenericOrbit.A0F a0q a1q b0q b1q ANFq xq] i)
        (![OG.GenericOrbit.B0F BNFq yq, OG.GenericOrbit.B0T upq vpq BNFq yq, OG.GenericOrbit.B1F c0q d0q BNFq yq, OG.GenericOrbit.B2F c0q d0q c1q d1q BNFq yq] j)
        = ∑ k, c k • WfamM k) :
    Submodule.span ℚ (↑rejectsF : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ := by
  have hGAtop : Submodule.span ℚ (Set.range
      (fun k : Fin 4 => ![OG.GenericOrbit.A2F ANFq xq, OG.GenericOrbit.A2T uq vq ANFq xq, OG.GenericOrbit.A1F a0q b0q ANFq xq, OG.GenericOrbit.A0F a0q a1q b0q b1q ANFq xq] k)) = ⊤ :=
    (orbit_spans_top_of_li3
      (fun k : Fin 4 => ![OG.GenericOrbit.A2F ANFq xq, OG.GenericOrbit.A2T uq vq ANFq xq, OG.GenericOrbit.A1F a0q b0q ANFq xq, OG.GenericOrbit.A0F a0q a1q b0q b1q ANFq xq] k)
      (fun k : Fin 4 => ![OG.GenericOrbit.B0F BNFq yq, OG.GenericOrbit.B0T upq vpq BNFq yq, OG.GenericOrbit.B1F c0q d0q BNFq yq, OG.GenericOrbit.B2F c0q d0q c1q d1q BNFq yq] k)
      hA hB).1
  have hGBtop : Submodule.span ℚ (Set.range
      (fun k : Fin 4 => ![OG.GenericOrbit.B0F BNFq yq, OG.GenericOrbit.B0T upq vpq BNFq yq, OG.GenericOrbit.B1F c0q d0q BNFq yq, OG.GenericOrbit.B2F c0q d0q c1q d1q BNFq yq] k)) = ⊤ :=
    (orbit_spans_top_of_li3
      (fun k : Fin 4 => ![OG.GenericOrbit.A2F ANFq xq, OG.GenericOrbit.A2T uq vq ANFq xq, OG.GenericOrbit.A1F a0q b0q ANFq xq, OG.GenericOrbit.A0F a0q a1q b0q b1q ANFq xq] k)
      (fun k : Fin 4 => ![OG.GenericOrbit.B0F BNFq yq, OG.GenericOrbit.B0T upq vpq BNFq yq, OG.GenericOrbit.B1F c0q d0q BNFq yq, OG.GenericOrbit.B2F c0q d0q c1q d1q BNFq yq] k)
      hA hB).2
  exact layered_chain_top rejectsF WfamM hRrange _ _ hGAtop hGBtop hmem


/-- **hRrange reusable form.**  The range of WfamM equals the rejectsF carrier
(the Finset.image WfamM Finset.univ backing set) - extracted from the
spanMtop' argument of gridcert_hsub for reuse by the layered route. -/
theorem rangeWfamM_rejectsF :
    Set.range WfamM = (rejectsF : Set (Fin 3 → Fin 3 → ℚ)) := by
  ext z
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    exact Set.mem_range.mpr ⟨k, rfl⟩

end OG.LayeredL5b
