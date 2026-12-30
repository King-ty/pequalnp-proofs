import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l25

/-! # L26: batch closures (seeds 501-508) — certificates + member dispatch
+ span-TOP + generic_branch per instance.  0-sorry. -/

namespace OG.LayeredL26

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL12 OG.LayeredL24 OG.LayeredL25

set_option maxHeartbeats 4000000 in
theorem EkD_eq_sum (k : Fin 9) : Ek24 k = ∑ j : Fin 9, certKD k j • FwvD j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek24, FwvD, certKD, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_D (k : Fin 9) :
    c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
        (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 k)
      ∈ rejects9 (AmatG ANFD uD vD a0D b0D a1D b1D)
          (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFD BNFD uD vD a0D b0D a1D b1D xD upD vpD c0D d0D c1D d1D yD
  · exact OG.LayeredL15.F0_mem_rejects9 ANFD BNFD uD vD a0D b0D a1D b1D xD upD vpD c0D d0D c1D d1D yD
  · exact OG.LayeredL15.F1_mem_rejects9 ANFD BNFD uD vD a0D b0D a1D b1D xD upD vpD c0D d0D c1D d1D yD
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFD BNFD uD vD a0D b0D a1D b1D xD upD vpD c0D d0D c1D d1D yD
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFD BNFD uD vD a0D b0D a1D b1D xD upD vpD c0D d0D c1D d1D yD
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFD BNFD uD vD a0D b0D a1D b1D xD upD vpD c0D d0D c1D d1D yD
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFD BNFD uD vD a0D b0D a1D b1D xD upD vpD c0D d0D c1D d1D yD
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFD BNFD uD vD a0D b0D a1D b1D xD upD vpD c0D d0D c1D d1D yD
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFD BNFD uD vD a0D b0D a1D b1D xD upD vpD c0D d0D c1D d1D yD

theorem EkD_mem_span (k : Fin 9) :
    Ek24 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFD uD vD a0D b0D a1D b1D)
        (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkD_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9D_bind j]
      exact member_word9_D j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S501 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFD uD vD a0D b0D a1D b1D)
        (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFD BNFD uD vD a0D b0D a1D b1D xD
    upD vpD c0D d0D c1D d1D yD Ek24 span_range_Ek24_top EkD_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S501
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFD uD vD a0D b0D a1D b1D) xD w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFD upD vpD c0D d0D c1D d1D) yD w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD
    P Q H uD vD upD vpD rfl rfl
    (by simp [Fin.sum_univ_three, vD, xD] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpD, yD] <;> norm_num)
    (rejects9 (AmatG ANFD uD vD a0D b0D a1D b1D)
      (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S501

set_option maxHeartbeats 4000000 in
theorem EkE_eq_sum (k : Fin 9) : Ek24 k = ∑ j : Fin 9, certKE k j • FwvE j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek24, FwvE, certKE, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_E (k : Fin 9) :
    c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
        (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 k)
      ∈ rejects9 (AmatG ANFE uE vE a0E b0E a1E b1E)
          (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFE BNFE uE vE a0E b0E a1E b1E xE upE vpE c0E d0E c1E d1E yE
  · exact OG.LayeredL15.F0_mem_rejects9 ANFE BNFE uE vE a0E b0E a1E b1E xE upE vpE c0E d0E c1E d1E yE
  · exact OG.LayeredL15.F1_mem_rejects9 ANFE BNFE uE vE a0E b0E a1E b1E xE upE vpE c0E d0E c1E d1E yE
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFE BNFE uE vE a0E b0E a1E b1E xE upE vpE c0E d0E c1E d1E yE
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFE BNFE uE vE a0E b0E a1E b1E xE upE vpE c0E d0E c1E d1E yE
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFE BNFE uE vE a0E b0E a1E b1E xE upE vpE c0E d0E c1E d1E yE
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFE BNFE uE vE a0E b0E a1E b1E xE upE vpE c0E d0E c1E d1E yE
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFE BNFE uE vE a0E b0E a1E b1E xE upE vpE c0E d0E c1E d1E yE
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFE BNFE uE vE a0E b0E a1E b1E xE upE vpE c0E d0E c1E d1E yE

theorem EkE_mem_span (k : Fin 9) :
    Ek24 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFE uE vE a0E b0E a1E b1E)
        (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkE_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9E_bind j]
      exact member_word9_E j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S502 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFE uE vE a0E b0E a1E b1E)
        (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFE BNFE uE vE a0E b0E a1E b1E xE
    upE vpE c0E d0E c1E d1E yE Ek24 span_range_Ek24_top EkE_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S502
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFE uE vE a0E b0E a1E b1E) xE w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFE upE vpE c0E d0E c1E d1E) yE w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE
    P Q H uE vE upE vpE rfl rfl
    (by simp [Fin.sum_univ_three, vE, xE] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpE, yE] <;> norm_num)
    (rejects9 (AmatG ANFE uE vE a0E b0E a1E b1E)
      (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S502

set_option maxHeartbeats 4000000 in
theorem EkF_eq_sum (k : Fin 9) : Ek24 k = ∑ j : Fin 9, certKF k j • FwvF j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek24, FwvF, certKF, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_F (k : Fin 9) :
    c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
        (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 k)
      ∈ rejects9 (AmatG ANFF uF vF a0F b0F a1F b1F)
          (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFF BNFF uF vF a0F b0F a1F b1F xF upF vpF c0F d0F c1F d1F yF
  · exact OG.LayeredL15.F0_mem_rejects9 ANFF BNFF uF vF a0F b0F a1F b1F xF upF vpF c0F d0F c1F d1F yF
  · exact OG.LayeredL15.F1_mem_rejects9 ANFF BNFF uF vF a0F b0F a1F b1F xF upF vpF c0F d0F c1F d1F yF
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFF BNFF uF vF a0F b0F a1F b1F xF upF vpF c0F d0F c1F d1F yF
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFF BNFF uF vF a0F b0F a1F b1F xF upF vpF c0F d0F c1F d1F yF
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFF BNFF uF vF a0F b0F a1F b1F xF upF vpF c0F d0F c1F d1F yF
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFF BNFF uF vF a0F b0F a1F b1F xF upF vpF c0F d0F c1F d1F yF
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFF BNFF uF vF a0F b0F a1F b1F xF upF vpF c0F d0F c1F d1F yF
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFF BNFF uF vF a0F b0F a1F b1F xF upF vpF c0F d0F c1F d1F yF

theorem EkF_mem_span (k : Fin 9) :
    Ek24 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFF uF vF a0F b0F a1F b1F)
        (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkF_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9F_bind j]
      exact member_word9_F j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S503 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFF uF vF a0F b0F a1F b1F)
        (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFF BNFF uF vF a0F b0F a1F b1F xF
    upF vpF c0F d0F c1F d1F yF Ek24 span_range_Ek24_top EkF_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S503
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFF uF vF a0F b0F a1F b1F) xF w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFF upF vpF c0F d0F c1F d1F) yF w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF
    P Q H uF vF upF vpF rfl rfl
    (by simp [Fin.sum_univ_three, vF, xF] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpF, yF] <;> norm_num)
    (rejects9 (AmatG ANFF uF vF a0F b0F a1F b1F)
      (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S503

set_option maxHeartbeats 4000000 in
theorem EkG_eq_sum (k : Fin 9) : Ek24 k = ∑ j : Fin 9, certKG k j • FwvG j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek24, FwvG, certKG, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_G (k : Fin 9) :
    c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
        (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 k)
      ∈ rejects9 (AmatG ANFG uG vG a0G b0G a1G b1G)
          (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFG BNFG uG vG a0G b0G a1G b1G xG upG vpG c0G d0G c1G d1G yG
  · exact OG.LayeredL15.F0_mem_rejects9 ANFG BNFG uG vG a0G b0G a1G b1G xG upG vpG c0G d0G c1G d1G yG
  · exact OG.LayeredL15.F1_mem_rejects9 ANFG BNFG uG vG a0G b0G a1G b1G xG upG vpG c0G d0G c1G d1G yG
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFG BNFG uG vG a0G b0G a1G b1G xG upG vpG c0G d0G c1G d1G yG
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFG BNFG uG vG a0G b0G a1G b1G xG upG vpG c0G d0G c1G d1G yG
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFG BNFG uG vG a0G b0G a1G b1G xG upG vpG c0G d0G c1G d1G yG
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFG BNFG uG vG a0G b0G a1G b1G xG upG vpG c0G d0G c1G d1G yG
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFG BNFG uG vG a0G b0G a1G b1G xG upG vpG c0G d0G c1G d1G yG
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFG BNFG uG vG a0G b0G a1G b1G xG upG vpG c0G d0G c1G d1G yG

theorem EkG_mem_span (k : Fin 9) :
    Ek24 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFG uG vG a0G b0G a1G b1G)
        (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkG_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9G_bind j]
      exact member_word9_G j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S504 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFG uG vG a0G b0G a1G b1G)
        (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFG BNFG uG vG a0G b0G a1G b1G xG
    upG vpG c0G d0G c1G d1G yG Ek24 span_range_Ek24_top EkG_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S504
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFG uG vG a0G b0G a1G b1G) xG w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFG upG vpG c0G d0G c1G d1G) yG w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG
    P Q H uG vG upG vpG rfl rfl
    (by simp [Fin.sum_univ_three, vG, xG] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpG, yG] <;> norm_num)
    (rejects9 (AmatG ANFG uG vG a0G b0G a1G b1G)
      (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S504

set_option maxHeartbeats 4000000 in
theorem EkH_eq_sum (k : Fin 9) : Ek24 k = ∑ j : Fin 9, certKH k j • FwvH j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek24, FwvH, certKH, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_H (k : Fin 9) :
    c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
        (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 k)
      ∈ rejects9 (AmatG ANFH uH vH a0H b0H a1H b1H)
          (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFH BNFH uH vH a0H b0H a1H b1H xH upH vpH c0H d0H c1H d1H yH
  · exact OG.LayeredL15.F0_mem_rejects9 ANFH BNFH uH vH a0H b0H a1H b1H xH upH vpH c0H d0H c1H d1H yH
  · exact OG.LayeredL15.F1_mem_rejects9 ANFH BNFH uH vH a0H b0H a1H b1H xH upH vpH c0H d0H c1H d1H yH
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFH BNFH uH vH a0H b0H a1H b1H xH upH vpH c0H d0H c1H d1H yH
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFH BNFH uH vH a0H b0H a1H b1H xH upH vpH c0H d0H c1H d1H yH
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFH BNFH uH vH a0H b0H a1H b1H xH upH vpH c0H d0H c1H d1H yH
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFH BNFH uH vH a0H b0H a1H b1H xH upH vpH c0H d0H c1H d1H yH
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFH BNFH uH vH a0H b0H a1H b1H xH upH vpH c0H d0H c1H d1H yH
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFH BNFH uH vH a0H b0H a1H b1H xH upH vpH c0H d0H c1H d1H yH

theorem EkH_mem_span (k : Fin 9) :
    Ek24 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFH uH vH a0H b0H a1H b1H)
        (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkH_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9H_bind j]
      exact member_word9_H j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S505 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFH uH vH a0H b0H a1H b1H)
        (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFH BNFH uH vH a0H b0H a1H b1H xH
    upH vpH c0H d0H c1H d1H yH Ek24 span_range_Ek24_top EkH_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S505
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFH uH vH a0H b0H a1H b1H) xH w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFH upH vpH c0H d0H c1H d1H) yH w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH
    P Q H uH vH upH vpH rfl rfl
    (by simp [Fin.sum_univ_three, vH, xH] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpH, yH] <;> norm_num)
    (rejects9 (AmatG ANFH uH vH a0H b0H a1H b1H)
      (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S505

set_option maxHeartbeats 4000000 in
theorem EkI_eq_sum (k : Fin 9) : Ek24 k = ∑ j : Fin 9, certKI k j • FwvI j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek24, FwvI, certKI, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_I (k : Fin 9) :
    c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
        (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 k)
      ∈ rejects9 (AmatG ANFI uI vI a0I b0I a1I b1I)
          (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL15.F0_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL15.F1_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFI BNFI uI vI a0I b0I a1I b1I xI upI vpI c0I d0I c1I d1I yI

theorem EkI_mem_span (k : Fin 9) :
    Ek24 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFI uI vI a0I b0I a1I b1I)
        (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkI_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9I_bind j]
      exact member_word9_I j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S506 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFI uI vI a0I b0I a1I b1I)
        (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFI BNFI uI vI a0I b0I a1I b1I xI
    upI vpI c0I d0I c1I d1I yI Ek24 span_range_Ek24_top EkI_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S506
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFI uI vI a0I b0I a1I b1I) xI w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFI upI vpI c0I d0I c1I d1I) yI w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI
    P Q H uI vI upI vpI rfl rfl
    (by simp [Fin.sum_univ_three, vI, xI] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpI, yI] <;> norm_num)
    (rejects9 (AmatG ANFI uI vI a0I b0I a1I b1I)
      (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S506

set_option maxHeartbeats 4000000 in
theorem EkJ_eq_sum (k : Fin 9) : Ek24 k = ∑ j : Fin 9, certKJ k j • FwvJ j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek24, FwvJ, certKJ, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_J (k : Fin 9) :
    c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
        (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 k)
      ∈ rejects9 (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
          (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ upJ vpJ c0J d0J c1J d1J yJ
  · exact OG.LayeredL15.F0_mem_rejects9 ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ upJ vpJ c0J d0J c1J d1J yJ
  · exact OG.LayeredL15.F1_mem_rejects9 ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ upJ vpJ c0J d0J c1J d1J yJ
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ upJ vpJ c0J d0J c1J d1J yJ
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ upJ vpJ c0J d0J c1J d1J yJ
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ upJ vpJ c0J d0J c1J d1J yJ
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ upJ vpJ c0J d0J c1J d1J yJ
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ upJ vpJ c0J d0J c1J d1J yJ
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ upJ vpJ c0J d0J c1J d1J yJ

theorem EkJ_mem_span (k : Fin 9) :
    Ek24 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
        (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkJ_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9J_bind j]
      exact member_word9_J j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S507 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
        (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFJ BNFJ uJ vJ a0J b0J a1J b1J xJ
    upJ vpJ c0J d0J c1J d1J yJ Ek24 span_range_Ek24_top EkJ_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S507
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFJ uJ vJ a0J b0J a1J b1J) xJ w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) yJ w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ
    P Q H uJ vJ upJ vpJ rfl rfl
    (by simp [Fin.sum_univ_three, vJ, xJ] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpJ, yJ] <;> norm_num)
    (rejects9 (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
      (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S507

set_option maxHeartbeats 4000000 in
theorem EkK_eq_sum (k : Fin 9) : Ek24 k = ∑ j : Fin 9, certKK k j • FwvK j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek24, FwvK, certKK, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_K (k : Fin 9) :
    c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
        (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 k)
      ∈ rejects9 (AmatG ANFK uK vK a0K b0K a1K b1K)
          (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFK BNFK uK vK a0K b0K a1K b1K xK upK vpK c0K d0K c1K d1K yK
  · exact OG.LayeredL15.F0_mem_rejects9 ANFK BNFK uK vK a0K b0K a1K b1K xK upK vpK c0K d0K c1K d1K yK
  · exact OG.LayeredL15.F1_mem_rejects9 ANFK BNFK uK vK a0K b0K a1K b1K xK upK vpK c0K d0K c1K d1K yK
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFK BNFK uK vK a0K b0K a1K b1K xK upK vpK c0K d0K c1K d1K yK
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFK BNFK uK vK a0K b0K a1K b1K xK upK vpK c0K d0K c1K d1K yK
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFK BNFK uK vK a0K b0K a1K b1K xK upK vpK c0K d0K c1K d1K yK
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFK BNFK uK vK a0K b0K a1K b1K xK upK vpK c0K d0K c1K d1K yK
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFK BNFK uK vK a0K b0K a1K b1K xK upK vpK c0K d0K c1K d1K yK
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFK BNFK uK vK a0K b0K a1K b1K xK upK vpK c0K d0K c1K d1K yK

theorem EkK_mem_span (k : Fin 9) :
    Ek24 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFK uK vK a0K b0K a1K b1K)
        (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkK_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9K_bind j]
      exact member_word9_K j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S508 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFK uK vK a0K b0K a1K b1K)
        (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFK BNFK uK vK a0K b0K a1K b1K xK
    upK vpK c0K d0K c1K d1K yK Ek24 span_range_Ek24_top EkK_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S508
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFK uK vK a0K b0K a1K b1K) xK w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFK upK vpK c0K d0K c1K d1K) yK w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK
    P Q H uK vK upK vpK rfl rfl
    (by simp [Fin.sum_univ_three, vK, xK] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpK, yK] <;> norm_num)
    (rejects9 (AmatG ANFK uK vK a0K b0K a1K b1K)
      (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S508

end OG.LayeredL26
