import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l28

/-! # L29: batch 3 closures (seeds 601-610).  0-sorry. -/

namespace OG.LayeredL29

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL12 OG.LayeredL27 OG.LayeredL28

set_option maxHeartbeats 4000000 in
theorem EkL_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKL k j • FwvL j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvL, certKL, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_L (k : Fin 9) :
    c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
        (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 k)
      ∈ rejects9 (AmatG ANFL uL vL a0L b0L a1L b1L)
          (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFL BNFL uL vL a0L b0L a1L b1L xL upL vpL c0L d0L c1L d1L yL
  · exact OG.LayeredL15.F0_mem_rejects9 ANFL BNFL uL vL a0L b0L a1L b1L xL upL vpL c0L d0L c1L d1L yL
  · exact OG.LayeredL15.F1_mem_rejects9 ANFL BNFL uL vL a0L b0L a1L b1L xL upL vpL c0L d0L c1L d1L yL
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFL BNFL uL vL a0L b0L a1L b1L xL upL vpL c0L d0L c1L d1L yL
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFL BNFL uL vL a0L b0L a1L b1L xL upL vpL c0L d0L c1L d1L yL
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFL BNFL uL vL a0L b0L a1L b1L xL upL vpL c0L d0L c1L d1L yL
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFL BNFL uL vL a0L b0L a1L b1L xL upL vpL c0L d0L c1L d1L yL
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFL BNFL uL vL a0L b0L a1L b1L xL upL vpL c0L d0L c1L d1L yL
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFL BNFL uL vL a0L b0L a1L b1L xL upL vpL c0L d0L c1L d1L yL

theorem EkL_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFL uL vL a0L b0L a1L b1L)
        (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkL_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9L_bind j]
      exact member_word9_L j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S601 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFL uL vL a0L b0L a1L b1L)
        (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFL BNFL uL vL a0L b0L a1L b1L xL
    upL vpL c0L d0L c1L d1L yL Ek27 span_range_Ek27_top EkL_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S601
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFL uL vL a0L b0L a1L b1L) xL w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFL upL vpL c0L d0L c1L d1L) yL w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL
    P Q H uL vL upL vpL rfl rfl
    (by simp [Fin.sum_univ_three, vL, xL] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpL, yL] <;> norm_num)
    (rejects9 (AmatG ANFL uL vL a0L b0L a1L b1L)
      (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S601

set_option maxHeartbeats 4000000 in
theorem EkM_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKM k j • FwvM j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvM, certKM, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_M (k : Fin 9) :
    c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
        (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 k)
      ∈ rejects9 (AmatG ANFM uM vM a0M b0M a1M b1M)
          (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFM BNFM uM vM a0M b0M a1M b1M xM upM vpM c0M d0M c1M d1M yM
  · exact OG.LayeredL15.F0_mem_rejects9 ANFM BNFM uM vM a0M b0M a1M b1M xM upM vpM c0M d0M c1M d1M yM
  · exact OG.LayeredL15.F1_mem_rejects9 ANFM BNFM uM vM a0M b0M a1M b1M xM upM vpM c0M d0M c1M d1M yM
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFM BNFM uM vM a0M b0M a1M b1M xM upM vpM c0M d0M c1M d1M yM
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFM BNFM uM vM a0M b0M a1M b1M xM upM vpM c0M d0M c1M d1M yM
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFM BNFM uM vM a0M b0M a1M b1M xM upM vpM c0M d0M c1M d1M yM
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFM BNFM uM vM a0M b0M a1M b1M xM upM vpM c0M d0M c1M d1M yM
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFM BNFM uM vM a0M b0M a1M b1M xM upM vpM c0M d0M c1M d1M yM
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFM BNFM uM vM a0M b0M a1M b1M xM upM vpM c0M d0M c1M d1M yM

theorem EkM_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFM uM vM a0M b0M a1M b1M)
        (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkM_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9M_bind j]
      exact member_word9_M j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S602 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFM uM vM a0M b0M a1M b1M)
        (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFM BNFM uM vM a0M b0M a1M b1M xM
    upM vpM c0M d0M c1M d1M yM Ek27 span_range_Ek27_top EkM_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S602
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFM uM vM a0M b0M a1M b1M) xM w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFM upM vpM c0M d0M c1M d1M) yM w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM
    P Q H uM vM upM vpM rfl rfl
    (by simp [Fin.sum_univ_three, vM, xM] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpM, yM] <;> norm_num)
    (rejects9 (AmatG ANFM uM vM a0M b0M a1M b1M)
      (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S602

set_option maxHeartbeats 4000000 in
theorem EkN_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKN k j • FwvN j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvN, certKN, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_N (k : Fin 9) :
    c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
        (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 k)
      ∈ rejects9 (AmatG ANFN uN vN a0N b0N a1N b1N)
          (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFN BNFN uN vN a0N b0N a1N b1N xN upN vpN c0N d0N c1N d1N yN
  · exact OG.LayeredL15.F0_mem_rejects9 ANFN BNFN uN vN a0N b0N a1N b1N xN upN vpN c0N d0N c1N d1N yN
  · exact OG.LayeredL15.F1_mem_rejects9 ANFN BNFN uN vN a0N b0N a1N b1N xN upN vpN c0N d0N c1N d1N yN
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFN BNFN uN vN a0N b0N a1N b1N xN upN vpN c0N d0N c1N d1N yN
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFN BNFN uN vN a0N b0N a1N b1N xN upN vpN c0N d0N c1N d1N yN
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFN BNFN uN vN a0N b0N a1N b1N xN upN vpN c0N d0N c1N d1N yN
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFN BNFN uN vN a0N b0N a1N b1N xN upN vpN c0N d0N c1N d1N yN
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFN BNFN uN vN a0N b0N a1N b1N xN upN vpN c0N d0N c1N d1N yN
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFN BNFN uN vN a0N b0N a1N b1N xN upN vpN c0N d0N c1N d1N yN

theorem EkN_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFN uN vN a0N b0N a1N b1N)
        (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkN_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9N_bind j]
      exact member_word9_N j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S603 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFN uN vN a0N b0N a1N b1N)
        (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFN BNFN uN vN a0N b0N a1N b1N xN
    upN vpN c0N d0N c1N d1N yN Ek27 span_range_Ek27_top EkN_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S603
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFN uN vN a0N b0N a1N b1N) xN w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFN upN vpN c0N d0N c1N d1N) yN w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN
    P Q H uN vN upN vpN rfl rfl
    (by simp [Fin.sum_univ_three, vN, xN] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpN, yN] <;> norm_num)
    (rejects9 (AmatG ANFN uN vN a0N b0N a1N b1N)
      (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S603

set_option maxHeartbeats 4000000 in
theorem EkO_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKO k j • FwvO j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvO, certKO, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_O (k : Fin 9) :
    c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
        (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 k)
      ∈ rejects9 (AmatG ANFO uO vO a0O b0O a1O b1O)
          (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFO BNFO uO vO a0O b0O a1O b1O xO upO vpO c0O d0O c1O d1O yO
  · exact OG.LayeredL15.F0_mem_rejects9 ANFO BNFO uO vO a0O b0O a1O b1O xO upO vpO c0O d0O c1O d1O yO
  · exact OG.LayeredL15.F1_mem_rejects9 ANFO BNFO uO vO a0O b0O a1O b1O xO upO vpO c0O d0O c1O d1O yO
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFO BNFO uO vO a0O b0O a1O b1O xO upO vpO c0O d0O c1O d1O yO
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFO BNFO uO vO a0O b0O a1O b1O xO upO vpO c0O d0O c1O d1O yO
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFO BNFO uO vO a0O b0O a1O b1O xO upO vpO c0O d0O c1O d1O yO
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFO BNFO uO vO a0O b0O a1O b1O xO upO vpO c0O d0O c1O d1O yO
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFO BNFO uO vO a0O b0O a1O b1O xO upO vpO c0O d0O c1O d1O yO
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFO BNFO uO vO a0O b0O a1O b1O xO upO vpO c0O d0O c1O d1O yO

theorem EkO_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFO uO vO a0O b0O a1O b1O)
        (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkO_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9O_bind j]
      exact member_word9_O j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S604 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFO uO vO a0O b0O a1O b1O)
        (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFO BNFO uO vO a0O b0O a1O b1O xO
    upO vpO c0O d0O c1O d1O yO Ek27 span_range_Ek27_top EkO_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S604
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFO uO vO a0O b0O a1O b1O) xO w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFO upO vpO c0O d0O c1O d1O) yO w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO
    P Q H uO vO upO vpO rfl rfl
    (by simp [Fin.sum_univ_three, vO, xO] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpO, yO] <;> norm_num)
    (rejects9 (AmatG ANFO uO vO a0O b0O a1O b1O)
      (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S604

set_option maxHeartbeats 4000000 in
theorem EkP_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKP k j • FwvP j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvP, certKP, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_P (k : Fin 9) :
    c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
        (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 k)
      ∈ rejects9 (AmatG ANFP uP vP a0P b0P a1P b1P)
          (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFP BNFP uP vP a0P b0P a1P b1P xP upP vpP c0P d0P c1P d1P yP
  · exact OG.LayeredL15.F0_mem_rejects9 ANFP BNFP uP vP a0P b0P a1P b1P xP upP vpP c0P d0P c1P d1P yP
  · exact OG.LayeredL15.F1_mem_rejects9 ANFP BNFP uP vP a0P b0P a1P b1P xP upP vpP c0P d0P c1P d1P yP
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFP BNFP uP vP a0P b0P a1P b1P xP upP vpP c0P d0P c1P d1P yP
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFP BNFP uP vP a0P b0P a1P b1P xP upP vpP c0P d0P c1P d1P yP
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFP BNFP uP vP a0P b0P a1P b1P xP upP vpP c0P d0P c1P d1P yP
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFP BNFP uP vP a0P b0P a1P b1P xP upP vpP c0P d0P c1P d1P yP
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFP BNFP uP vP a0P b0P a1P b1P xP upP vpP c0P d0P c1P d1P yP
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFP BNFP uP vP a0P b0P a1P b1P xP upP vpP c0P d0P c1P d1P yP

theorem EkP_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFP uP vP a0P b0P a1P b1P)
        (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkP_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9P_bind j]
      exact member_word9_P j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S605 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFP uP vP a0P b0P a1P b1P)
        (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFP BNFP uP vP a0P b0P a1P b1P xP
    upP vpP c0P d0P c1P d1P yP Ek27 span_range_Ek27_top EkP_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S605
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFP uP vP a0P b0P a1P b1P) xP w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFP upP vpP c0P d0P c1P d1P) yP w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP
    P Q H uP vP upP vpP rfl rfl
    (by simp [Fin.sum_univ_three, vP, xP] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpP, yP] <;> norm_num)
    (rejects9 (AmatG ANFP uP vP a0P b0P a1P b1P)
      (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S605

set_option maxHeartbeats 4000000 in
theorem EkQ_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKQ k j • FwvQ j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvQ, certKQ, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_Q (k : Fin 9) :
    c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
        (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 k)
      ∈ rejects9 (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
          (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ upQ vpQ c0Q d0Q c1Q d1Q yQ
  · exact OG.LayeredL15.F0_mem_rejects9 ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ upQ vpQ c0Q d0Q c1Q d1Q yQ
  · exact OG.LayeredL15.F1_mem_rejects9 ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ upQ vpQ c0Q d0Q c1Q d1Q yQ
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ upQ vpQ c0Q d0Q c1Q d1Q yQ
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ upQ vpQ c0Q d0Q c1Q d1Q yQ
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ upQ vpQ c0Q d0Q c1Q d1Q yQ
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ upQ vpQ c0Q d0Q c1Q d1Q yQ
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ upQ vpQ c0Q d0Q c1Q d1Q yQ
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ upQ vpQ c0Q d0Q c1Q d1Q yQ

theorem EkQ_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
        (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkQ_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9Q_bind j]
      exact member_word9_Q j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S606 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
        (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFQ BNFQ uQ vQ a0Q b0Q a1Q b1Q xQ
    upQ vpQ c0Q d0Q c1Q d1Q yQ Ek27 span_range_Ek27_top EkQ_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S606
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q) xQ w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) yQ w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ
    P Q H uQ vQ upQ vpQ rfl rfl
    (by simp [Fin.sum_univ_three, vQ, xQ] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpQ, yQ] <;> norm_num)
    (rejects9 (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
      (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S606

set_option maxHeartbeats 4000000 in
theorem EkR_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKR k j • FwvR j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvR, certKR, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_R (k : Fin 9) :
    c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
        (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 k)
      ∈ rejects9 (AmatG ANFR uR vR a0R b0R a1R b1R)
          (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFR BNFR uR vR a0R b0R a1R b1R xR upR vpR c0R d0R c1R d1R yR
  · exact OG.LayeredL15.F0_mem_rejects9 ANFR BNFR uR vR a0R b0R a1R b1R xR upR vpR c0R d0R c1R d1R yR
  · exact OG.LayeredL15.F1_mem_rejects9 ANFR BNFR uR vR a0R b0R a1R b1R xR upR vpR c0R d0R c1R d1R yR
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFR BNFR uR vR a0R b0R a1R b1R xR upR vpR c0R d0R c1R d1R yR
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFR BNFR uR vR a0R b0R a1R b1R xR upR vpR c0R d0R c1R d1R yR
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFR BNFR uR vR a0R b0R a1R b1R xR upR vpR c0R d0R c1R d1R yR
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFR BNFR uR vR a0R b0R a1R b1R xR upR vpR c0R d0R c1R d1R yR
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFR BNFR uR vR a0R b0R a1R b1R xR upR vpR c0R d0R c1R d1R yR
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFR BNFR uR vR a0R b0R a1R b1R xR upR vpR c0R d0R c1R d1R yR

theorem EkR_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFR uR vR a0R b0R a1R b1R)
        (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkR_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9R_bind j]
      exact member_word9_R j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S607 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFR uR vR a0R b0R a1R b1R)
        (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFR BNFR uR vR a0R b0R a1R b1R xR
    upR vpR c0R d0R c1R d1R yR Ek27 span_range_Ek27_top EkR_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S607
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFR uR vR a0R b0R a1R b1R) xR w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFR upR vpR c0R d0R c1R d1R) yR w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR
    P Q H uR vR upR vpR rfl rfl
    (by simp [Fin.sum_univ_three, vR, xR] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpR, yR] <;> norm_num)
    (rejects9 (AmatG ANFR uR vR a0R b0R a1R b1R)
      (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S607

set_option maxHeartbeats 4000000 in
theorem EkS_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKS k j • FwvS j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvS, certKS, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_S (k : Fin 9) :
    c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
        (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 k)
      ∈ rejects9 (AmatG ANFS uS vS a0S b0S a1S b1S)
          (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFS BNFS uS vS a0S b0S a1S b1S xS upS vpS c0S d0S c1S d1S yS
  · exact OG.LayeredL15.F0_mem_rejects9 ANFS BNFS uS vS a0S b0S a1S b1S xS upS vpS c0S d0S c1S d1S yS
  · exact OG.LayeredL15.F1_mem_rejects9 ANFS BNFS uS vS a0S b0S a1S b1S xS upS vpS c0S d0S c1S d1S yS
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFS BNFS uS vS a0S b0S a1S b1S xS upS vpS c0S d0S c1S d1S yS
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFS BNFS uS vS a0S b0S a1S b1S xS upS vpS c0S d0S c1S d1S yS
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFS BNFS uS vS a0S b0S a1S b1S xS upS vpS c0S d0S c1S d1S yS
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFS BNFS uS vS a0S b0S a1S b1S xS upS vpS c0S d0S c1S d1S yS
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFS BNFS uS vS a0S b0S a1S b1S xS upS vpS c0S d0S c1S d1S yS
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFS BNFS uS vS a0S b0S a1S b1S xS upS vpS c0S d0S c1S d1S yS

theorem EkS_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFS uS vS a0S b0S a1S b1S)
        (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkS_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9S_bind j]
      exact member_word9_S j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S608 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFS uS vS a0S b0S a1S b1S)
        (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFS BNFS uS vS a0S b0S a1S b1S xS
    upS vpS c0S d0S c1S d1S yS Ek27 span_range_Ek27_top EkS_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S608
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFS uS vS a0S b0S a1S b1S) xS w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFS upS vpS c0S d0S c1S d1S) yS w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS
    P Q H uS vS upS vpS rfl rfl
    (by simp [Fin.sum_univ_three, vS, xS] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpS, yS] <;> norm_num)
    (rejects9 (AmatG ANFS uS vS a0S b0S a1S b1S)
      (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S608

set_option maxHeartbeats 4000000 in
theorem EkT_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKT k j • FwvT j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvT, certKT, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_T (k : Fin 9) :
    c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
        (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 k)
      ∈ rejects9 (AmatG ANFT uT vT a0T b0T a1T b1T)
          (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFT BNFT uT vT a0T b0T a1T b1T xT upT vpT c0T d0T c1T d1T yT
  · exact OG.LayeredL15.F0_mem_rejects9 ANFT BNFT uT vT a0T b0T a1T b1T xT upT vpT c0T d0T c1T d1T yT
  · exact OG.LayeredL15.F1_mem_rejects9 ANFT BNFT uT vT a0T b0T a1T b1T xT upT vpT c0T d0T c1T d1T yT
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFT BNFT uT vT a0T b0T a1T b1T xT upT vpT c0T d0T c1T d1T yT
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFT BNFT uT vT a0T b0T a1T b1T xT upT vpT c0T d0T c1T d1T yT
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFT BNFT uT vT a0T b0T a1T b1T xT upT vpT c0T d0T c1T d1T yT
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFT BNFT uT vT a0T b0T a1T b1T xT upT vpT c0T d0T c1T d1T yT
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFT BNFT uT vT a0T b0T a1T b1T xT upT vpT c0T d0T c1T d1T yT
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFT BNFT uT vT a0T b0T a1T b1T xT upT vpT c0T d0T c1T d1T yT

theorem EkT_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFT uT vT a0T b0T a1T b1T)
        (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkT_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9T_bind j]
      exact member_word9_T j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S609 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFT uT vT a0T b0T a1T b1T)
        (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFT BNFT uT vT a0T b0T a1T b1T xT
    upT vpT c0T d0T c1T d1T yT Ek27 span_range_Ek27_top EkT_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S609
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFT uT vT a0T b0T a1T b1T) xT w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFT upT vpT c0T d0T c1T d1T) yT w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT
    P Q H uT vT upT vpT rfl rfl
    (by simp [Fin.sum_univ_three, vT, xT] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpT, yT] <;> norm_num)
    (rejects9 (AmatG ANFT uT vT a0T b0T a1T b1T)
      (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S609

set_option maxHeartbeats 4000000 in
theorem EkU_eq_sum (k : Fin 9) : Ek27 k = ∑ j : Fin 9, certKU k j • FwvU j := by
  funext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_ofNat]
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [Ek27, FwvU, certKU, Fin.reduceFinMk] <;> ring_nf <;> norm_num

theorem member_word9_U (k : Fin 9) :
    c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
        (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 k)
      ∈ rejects9 (AmatG ANFU uU vU a0U b0U a1U b1U)
          (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU := by
  fin_cases k
  · exact OG.LayeredL15.NF_mem_rejects9 ANFU BNFU uU vU a0U b0U a1U b1U xU upU vpU c0U d0U c1U d1U yU
  · exact OG.LayeredL15.F0_mem_rejects9 ANFU BNFU uU vU a0U b0U a1U b1U xU upU vpU c0U d0U c1U d1U yU
  · exact OG.LayeredL15.F1_mem_rejects9 ANFU BNFU uU vU a0U b0U a1U b1U xU upU vpU c0U d0U c1U d1U yU
  · exact OG.LayeredL16.NF2F_mem_rejects9 ANFU BNFU uU vU a0U b0U a1U b1U xU upU vpU c0U d0U c1U d1U yU
  · exact OG.LayeredL16.NF2T_mem_rejects9 ANFU BNFU uU vU a0U b0U a1U b1U xU upU vpU c0U d0U c1U d1U yU
  · exact OG.LayeredL17.NF1F_mem_rejects9 ANFU BNFU uU vU a0U b0U a1U b1U xU upU vpU c0U d0U c1U d1U yU
  · exact OG.LayeredL17.NF1T_mem_rejects9 ANFU BNFU uU vU a0U b0U a1U b1U xU upU vpU c0U d0U c1U d1U yU
  · exact OG.LayeredL17.NF0F_mem_rejects9 ANFU BNFU uU vU a0U b0U a1U b1U xU upU vpU c0U d0U c1U d1U yU
  · exact OG.LayeredL17.NF0T_mem_rejects9 ANFU BNFU uU vU a0U b0U a1U b1U xU upU vpU c0U d0U c1U d1U yU

theorem EkU_mem_span (k : Fin 9) :
    Ek27 k ∈ Submodule.span ℚ (↑(rejects9 (AmatG ANFU uU vU a0U b0U a1U b1U)
        (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU) : Set (Fin 3 → Fin 3 → ℚ)) := by
  rw [EkU_eq_sum k]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by
      rw [← word9U_bind j]
      exact member_word9_U j))

set_option maxHeartbeats 4000000 in
theorem rejects9_span_top_S610 :
    Submodule.span ℚ (↑(rejects9 (AmatG ANFU uU vU a0U b0U a1U b1U)
        (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU) : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  OG.LayeredL19.rejects9_span_top_of_certs ANFU BNFU uU vU a0U b0U a1U b1U xU
    upU vpU c0U d0U c1U d1U yU Ek27 span_range_Ek27_top EkU_mem_span

set_option maxHeartbeats 4000000 in
theorem generic_branch_S610
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm (AmatG ANFU uU vU a0U b0U a1U b1U) xU w i)
        * (∑ j, Q 2 k j * runm (BmatG BNFU upU vpU c0U d0U c1U d1U) yU w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.SpanTop.generic_branch_of_span_top
    (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU
    P Q H uU vU upU vpU rfl rfl
    (by simp [Fin.sum_univ_three, vU, xU] <;> norm_num)
    (by simp [Fin.sum_univ_three, vpU, yU] <;> norm_num)
    (rejects9 (AmatG ANFU uU vU a0U b0U a1U b1U)
      (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU)
    (fun r hr => by
      obtain ⟨w, hw, heq⟩ := OG.SpanTop.rejects9_hsub _ _ _ _ r hr
      exact ⟨w, hw, heq⟩)
    rejects9_span_top_S610

end OG.LayeredL29
