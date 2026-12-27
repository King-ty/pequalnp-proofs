import Mathlib
import PEqualNP.Outside.pnp34f01ea9_cert_interface

/-! Greedy-pivot interface: if the word functionals, processed in a fixed
    order, each add a new independent direction (v k ∉ span of the earlier
    ones), then the nine functionals are linearly independent and their span
    is TOP.  This is the formal target of the greedy pivot process observed
    to succeed on all ~860 numerical instances.  0-sorry. -/

namespace OG.GreedyIface

open OG.CertInterface

theorem span_top_of_greedy (v : Fin 9 → Fin 3 → Fin 3 → ℚ)
    (hstep : ∀ k : Fin 9, v k ∉ Submodule.span ℚ (v '' {j : Fin 9 | j.val < k.val})) :
    Submodule.span ℚ (Set.range v) = ⊤ := by
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hg0
    set S : Finset (Fin 9) := Finset.filter (fun i => g i ≠ 0) Finset.univ with hS
    have hSne : S.Nonempty := by
      by_contra hempty
      push_neg at hempty
      have hall : ∀ i, g i = 0 := by
        intro i
        have hi : i ∉ S := by rw [hempty]; simp
        simpa [hS] using hi
      exact hg0 hall
    obtain ⟨m, hmS⟩ := hSne
    obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image (fun i => i.val) ⟨m, hmS⟩
    have hmemk : g k ≠ 0 := by
      have hk : k ∈ S := hkS
      simpa [hS] using hk
    have hbelow : ∀ i ∈ S.erase k, i.val < k.val := by
      intro i hi
      have hiS : i ∈ S := Finset.mem_of_mem_erase hi
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      have h1 := hkmax i hiS
      omega
    have hsumS : ∑ i ∈ S, g i • v i = 0 := by
      have h1 : ∑ i ∈ S, g i • v i = ∑ i ∈ Finset.univ, g i • v i :=
        Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by
          have hx0 : g x = 0 := by simpa [hS] using hx
          simp [hx0])
      rw [h1, hg]
    have hsplit : g k • v k = -(∑ i ∈ S.erase k, g i • v i) := by
      have h2 : ∑ i ∈ S, g i • v i
          = g k • v k + ∑ i ∈ S.erase k, g i • v i := by
        conv_lhs => rw [(Finset.insert_erase hkS).symm]
        rw [Finset.sum_insert (Finset.notMem_erase k S)]
      have h4 : g k • v k + ∑ i ∈ S.erase k, g i • v i = 0 := by
        rw [← h2]; exact hsumS
      exact eq_neg_of_add_eq_zero_left h4
    have hmem : ∑ i ∈ S.erase k, g i • v i ∈ Submodule.span ℚ (v '' {j : Fin 9 | j.val < k.val}) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      refine Submodule.smul_mem _ _ ?_
      have himg : v i ∈ v '' {j : Fin 9 | j.val < k.val} :=
        Set.mem_image_of_mem _ (hbelow i hi)
      exact Submodule.subset_span himg
    have hvs : g k • v k ∈ Submodule.span ℚ (v '' {j : Fin 9 | j.val < k.val}) := by
      rw [hsplit]
      exact Submodule.neg_mem _ hmem
    have hvk : v k ∈ Submodule.span ℚ (v '' {j : Fin 9 | j.val < k.val}) := by
      have h := Submodule.smul_mem _ ((g k)⁻¹) hvs
      rwa [smul_smul, inv_mul_cancel₀ hmemk, one_smul] at h
    exact hstep k hvk

  have hcard : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = 9 := by
    rw [finrank_span_eq_card hli]
    simp
  have htop : Module.finrank ℚ (Fin 3 → Fin 3 → ℚ) = 9 := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  exact Submodule.eq_top_of_finrank_eq (by rw [hcard, htop])

end OG.GreedyIface

/-- General 9-dimensional version: stepwise nonzero pivots in any 9-dim
    rational space give a spanning family. -/
theorem span_top_of_greedy_gen {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (v : Fin 9 → V) (hstep : ∀ k : Fin 9, v k ∉ Submodule.span ℚ (v '' {j : Fin 9 | j.val < k.val}))
    (hdim : Module.finrank ℚ V = 9) :
    Submodule.span ℚ (Set.range v) = ⊤ := by
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hg0
    set S : Finset (Fin 9) := Finset.filter (fun i => g i ≠ 0) Finset.univ with hS
    have hSne : S.Nonempty := by
      by_contra hempty
      push_neg at hempty
      have hall : ∀ i, g i = 0 := by
        intro i
        have hi : i ∉ S := by rw [hempty]; simp
        simpa [hS] using hi
      exact hg0 hall
    obtain ⟨m, hmS⟩ := hSne
    obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image (fun i => i.val) ⟨m, hmS⟩
    have hmemk : g k ≠ 0 := by
      have hk : k ∈ S := hkS
      simpa [hS] using hk
    have hbelow : ∀ i ∈ S.erase k, i.val < k.val := by
      intro i hi
      have hiS : i ∈ S := Finset.mem_of_mem_erase hi
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      have h1 := hkmax i hiS
      omega
    have hsumS : ∑ i ∈ S, g i • v i = 0 := by
      have h1 : ∑ i ∈ S, g i • v i = ∑ i ∈ Finset.univ, g i • v i :=
        Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by
          have hx0 : g x = 0 := by simpa [hS] using hx
          simp [hx0])
      rw [h1, hg]
    have hsplit : g k • v k = -(∑ i ∈ S.erase k, g i • v i) := by
      have h2 : ∑ i ∈ S, g i • v i = g k • v k + ∑ i ∈ S.erase k, g i • v i := by
        conv_lhs => rw [(Finset.insert_erase hkS).symm]
        rw [Finset.sum_insert (Finset.notMem_erase k S)]
      have h4 : g k • v k + ∑ i ∈ S.erase k, g i • v i = 0 := by
        rw [← h2]; exact hsumS
      exact eq_neg_of_add_eq_zero_left h4
    have hmem : ∑ i ∈ S.erase k, g i • v i ∈ Submodule.span ℚ (v '' {j : Fin 9 | j.val < k.val}) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      refine Submodule.smul_mem _ _ ?_
      have himg : v i ∈ v '' {j : Fin 9 | j.val < k.val} :=
        Set.mem_image_of_mem _ (hbelow i hi)
      exact Submodule.subset_span himg
    have hvs : g k • v k ∈ Submodule.span ℚ (v '' {j : Fin 9 | j.val < k.val}) := by
      rw [hsplit]
      exact Submodule.neg_mem _ hmem
    have hvk : v k ∈ Submodule.span ℚ (v '' {j : Fin 9 | j.val < k.val}) := by
      have h := Submodule.smul_mem _ ((g k)⁻¹) hvs
      rwa [smul_smul, inv_mul_cancel₀ hmemk, one_smul] at h
    exact hstep k hvk
  have hcard : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = 9 := by
    rw [finrank_span_eq_card hli]
    simp
  exact Submodule.eq_top_of_finrank_eq (by rw [hcard, hdim])
