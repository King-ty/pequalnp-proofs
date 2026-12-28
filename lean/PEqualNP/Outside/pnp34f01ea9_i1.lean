import Mathlib
import PEqualNP.Outside.pnp34f01ea9_degen

namespace OG.I1

open OG.Degen

/- (I-1) 的 Lean 形式化：fit 差分下 F_[NT] = F_[NF] + ν • (a⊗u')，ξ=vᵀx=0。无 sorry。 -/

def mv (M : Fin 3 → Fin 3 → ℚ) (x : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => ∑ j, M i j * x j

def outerM (u v : Fin 3 → ℚ) : Fin 3 → Fin 3 → ℚ := fun i j => u i * v j

theorem mv_add (M : Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ) :
    mv M (x + y) = mv M x + mv M y := by
  funext i; simp only [mv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem mv_smul (M : Fin 3 → Fin 3 → ℚ) (k : ℚ) (x : Fin 3 → ℚ) :
    mv M (k • x) = k • mv M x := by
  funext i
  simp only [mv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mv_addM (M N : Fin 3 → Fin 3 → ℚ) (x : Fin 3 → ℚ) :
    mv (M + N) x = mv M x + mv N x := by
  funext i
  simp only [mv, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mv_outer (u v x : Fin 3 → ℚ) :
    mv (outerM u v) x = (∑ j, v j * x j) • u := by
  funext i
  simp only [mv, outerM, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem i1 (A_NF A_NT B0 B_NT : Fin 3 → Fin 3 → ℚ)
    (u v u' v' x y : Fin 3 → ℚ)
    (hA : A_NT = A_NF + outerM u v)
    (hB : B_NT = B0 + outerM u' v')
    (hxi : ∑ j, v j * x j = 0) :
    outerM (mv A_NT x) (mv B_NT y) =
      outerM (mv A_NF x) (mv B0 y) +
        (∑ j, v' j * y j) • outerM (mv A_NF x) u' := by
  have h1 : mv A_NT x = mv A_NF x := by
    rw [hA, mv_addM, mv_outer, hxi, zero_smul, add_zero]
  have h2 : mv B_NT y = mv B0 y + (∑ j, v' j * y j) • u' := by
    rw [hB, mv_addM, mv_outer]
  rw [h1, h2]
  unfold outerM
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring


/- (I-2)：ξ=0 时 F_[T2] − F_[F2] = γ • (a⊗u')，其中 γ = δᵀy（δ = v'+h'0b̄0+h'1b̄1 的像）。 -/

theorem i2 (A_F2 A_T2 B_F2 B_T2 : Fin 3 → Fin 3 → ℚ)
    (u v u' δ x y : Fin 3 → ℚ) (γ : ℚ)
    (hA : A_T2 = A_F2 + outerM u v)
    (hB : B_T2 = B_F2 + outerM u' δ)
    (hxi : ∑ j, v j * x j = 0)
    (hγ : ∑ j, δ j * y j = γ) :
    outerM (mv A_T2 x) (mv B_T2 y) =
      outerM (mv A_F2 x) (mv B_F2 y) + γ • outerM (mv A_F2 x) u' := by
  have h1 : mv A_T2 x = mv A_F2 x := by
    rw [hA, mv_addM, mv_outer, hxi, zero_smul, add_zero]
  have h2 : mv B_T2 y = mv B_F2 y + γ • u' := by
    rw [hB, mv_addM, mv_outer, hγ]
  rw [h1, h2]
  unfold outerM
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring


/- ξ=0 支路子情形闭合（无 sorry）： -/

/-- ν=0：F_[NT]=F_[NF]∈rejects ⟹ 与 [NT] accept 矛盾。 -/
theorem nu0_kill (A_NF A_NT B0 B_NT C : Fin 3 → Fin 3 → ℚ)
    (u v u' v' x y : Fin 3 → ℚ)
    (hA : A_NT = A_NF + outerM u v) (hB : B_NT = B0 + outerM u' v')
    (hxi : ∑ j, v j * x j = 0) (hnu : ∑ j, v' j * y j = 0)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hr : ∀ r ∈ rejects, pair C r = 0)
    (hNFmem : outerM (mv A_NF x) (mv B0 y) ∈ rejects)
    (hNTne : pair C (outerM (mv A_NT x) (mv B_NT y)) ≠ 0) : False := by
  have hI1 := i1 A_NF A_NT B0 B_NT u v u' v' x y hA hB hxi
  rw [hnu, zero_smul, add_zero] at hI1
  exact hNTne (hr _ (Finset.mem_coe.mpr hNFmem) ▸ hI1 ▸ rfl) |>.elim

/-- γ=0：F_[T2]=F_[F2]∈rejects (c∈{0,1}) ⟹ 与 [T2] accept 矛盾。 -/
theorem gamma0_kill (A_F2 A_T2 B_F2 B_T2 C : Fin 3 → Fin 3 → ℚ)
    (u v u' δ x y : Fin 3 → ℚ)
    (hA : A_T2 = A_F2 + outerM u v) (hB : B_T2 = B_F2 + outerM u' δ)
    (hxi : ∑ j, v j * x j = 0) (hγ : ∑ j, δ j * y j = 0)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hr : ∀ r ∈ rejects, pair C r = 0)
    (hF2mem : outerM (mv A_F2 x) (mv B_F2 y) ∈ rejects)
    (hT2ne : pair C (outerM (mv A_T2 x) (mv B_T2 y)) ≠ 0) : False := by
  have hI2 := i2 A_F2 A_T2 B_F2 B_T2 u v u' δ x y 0 hA hB hxi hγ
  rw [zero_smul, add_zero] at hI2
  exact hT2ne (hr _ (Finset.mem_coe.mpr hF2mem) ▸ hI2 ▸ rfl) |>.elim

/-- ξ=0 主情形（退化支路）：a⊗u'∈span rejects 时 [NT] kill。 -/
theorem xi0_kill (A_NF A_NT B0 B_NT C : Fin 3 → Fin 3 → ℚ)
    (u v u' v' x y : Fin 3 → ℚ)
    (hA : A_NT = A_NF + outerM u v) (hB : B_NT = B0 + outerM u' v')
    (hxi : ∑ j, v j * x j = 0)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hr : ∀ r ∈ rejects, pair C r = 0)
    (hNFmem : outerM (mv A_NF x) (mv B0 y) ∈ rejects)
    (hmem : (fun i j => mv A_NF x i * u' j) ∈ Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)))
    (hNTne : pair C (outerM (mv A_NT x) (mv B_NT y)) ≠ 0) : False := by
  have hI1 := i1 A_NF A_NT B0 B_NT u v u' v' x y hA hB hxi
  unfold outerM at hI1
  exact kill_of_outer_in_span (C := C) rejects hr (mv A_NF x) u' hmem (∑ j, v' j * y j)
    (fun i j => mv A_NF x i * mv B0 y j) (fun i j => mv A_NT x i * mv B_NT y j) hI1
    (hr _ (Finset.mem_coe.mpr hNFmem)) hNTne


/- score 桥接：hub 语句的 rank-2 分数 = pair(C,F_w)，C i j = ∑ k, P c k i * Q c k j。 -/

def CofPQ (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ) (c : Fin 3) : Fin 3 → Fin 3 → ℚ :=
  fun i j => ∑ k, P c k i * Q c k j

theorem score_pair (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ) (c : Fin 3) (α β : Fin 3 → ℚ) :
    pair (CofPQ P Q c) (outerM α β) =
      ∑ k, (∑ i, P c k i * α i) * (∑ j, Q c k j * β j) := by
  have hl : pair (CofPQ P Q c) (outerM α β)
      = ∑ i, ∑ j, ∑ k, α i * β j * (P c k i * Q c k j) := by
    unfold pair outerM CofPQ
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.mul_sum Finset.univ (fun k : Fin 2 => P c k i * Q c k j) (α i * β j)
  have hr2 : (∑ k, (∑ i, P c k i * α i) * (∑ j, Q c k j * β j))
      = ∑ k, ∑ i, ∑ j, P c k i * α i * (Q c k j * β j) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.mul_sum Finset.univ (fun j : Fin 3 => Q c k j * β j) (P c k i * α i)
  have L1 : (∑ i, ∑ j, ∑ k, α i * β j * (P c k i * Q c k j))
      = ∑ k, ∑ i, ∑ j, α i * β j * (P c k i * Q c k j) := by
    have s1 : ∀ i : Fin 3, (∑ j, ∑ k, α i * β j * (P c k i * Q c k j))
        = ∑ k, ∑ j, α i * β j * (P c k i * Q c k j) := fun _ => Finset.sum_comm
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => s1 i)]
    exact Finset.sum_comm
  rw [hl, hr2, L1]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring


/- reject 前提实例化：任务前提（score≠0 ↔ accept）+ w 在色 c 被 reject ⟹ pair C F_w = 0。 -/

theorem reject_pair_zero (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ) (c : Fin 3) (α β : Fin 3 → ℚ)
    (Acc : Prop)
    (H : (∑ k, (∑ i, P c k i * α i) * (∑ j, Q c k j * β j)) ≠ 0 ↔ Acc)
    (hrej : ¬ Acc) :
    pair (CofPQ P Q c) (outerM α β) = 0 := by
  have h0 : (∑ k, (∑ i, P c k i * α i) * (∑ j, Q c k j * β j)) = 0 :=
    not_not.mp (fun hne => hrej (H.mp hne))
  rw [score_pair P Q c α β]
  exact h0


/- rejects 集装配：被 reject 的词泛函集上，pair C 全零。 -/

theorem rejects_hr {ι : Type*} (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ) (c : Fin 3)
    (α β : ι → Fin 3 → ℚ) (s : Finset ι)
    (Acc : ι → Prop)
    (H : ∀ i ∈ s, (∑ k, (∑ i', P c k i' * α i i') * (∑ j, Q c k j * β i j)) ≠ 0 ↔ Acc i)
    (hrej : ∀ i ∈ s, ¬ Acc i) :
    ∀ r ∈ s.image (fun i => outerM (α i) (β i)),
      pair (CofPQ P Q c) r = 0 := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
  exact reject_pair_zero P Q c (α i) (β i) (Acc i) (H i hi) (hrej i hi)

end OG.I1
