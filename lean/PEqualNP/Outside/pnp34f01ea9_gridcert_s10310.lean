import Mathlib
import PEqualNP.Outside.pnp34f01ea9_greedy_iface
set_option maxHeartbeats 2000000

namespace OG.GridCertS10310

open OG.GreedyIface OG.CertInterface

def R0 : Fin 9 → ℚ := ![(1 : ℚ), (-33 / 19 : ℚ), (26 / 19 : ℚ), (-3 / 8 : ℚ), (99 / 152 : ℚ), (-39 / 76 : ℚ), (1 : ℚ), (-33 / 19 : ℚ), (26 / 19 : ℚ)]
def R1 : Fin 9 → ℚ := ![(0 : ℚ), (1 : ℚ), (-12 / 5 : ℚ), (-24453 / 32000 : ℚ), (-63129 / 32000 : ℚ), (109989 / 16000 : ℚ), (1881 / 4000 : ℚ), (7933 / 4000 : ℚ), (-12153 / 2000 : ℚ)]
def R2 : Fin 9 → ℚ := ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-33 / 19 : ℚ), (26 / 19 : ℚ), (40 / 483 : ℚ), (-440 / 3059 : ℚ), (1040 / 9177 : ℚ)]
def R3 : Fin 9 → ℚ := ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-12 / 5 : ℚ), (-1689347 / 18981900 : ℚ), (-1960271 / 18981900 : ℚ), (4717411 / 9490950 : ℚ)]
def R4 : Fin 9 → ℚ := ![(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (-27 / 32 : ℚ), (598697 / 529920 : ℚ), (-2182579 / 529920 : ℚ), (1913399 / 264960 : ℚ)]
def R5 : Fin 9 → ℚ := ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (4143842753 / 11799149040 : ℚ), (67012722629 / 11799149040 : ℚ), (-93870149089 / 5899574520 : ℚ)]
def R6 : Fin 9 → ℚ := ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-9983148013 / 17464370027 : ℚ), (-37318094486 / 17464370027 : ℚ)]
def R7 : Fin 9 → ℚ := ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-4414152983516 / 1804714830289 : ℚ)]
def R8 : Fin 9 → ℚ := ![(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]
def W0 : Fin 9 → ℚ := ![(152 : ℚ), (-264 : ℚ), (208 : ℚ), (-57 : ℚ), (99 : ℚ), (-78 : ℚ), (152 : ℚ), (-264 : ℚ), (208 : ℚ)]
def W1 : Fin 9 → ℚ := ![(-110 : ℚ), (-230 : ℚ), (860 : ℚ), (363 : ℚ), (759 : ℚ), (-2838 : ℚ), (-308 : ℚ), (-644 : ℚ), (2408 : ℚ)]
def W2 : Fin 9 → ℚ := ![(-19 : ℚ), (33 : ℚ), (-26 : ℚ), (-1140 : ℚ), (1980 : ℚ), (-1560 : ℚ), (-114 : ℚ), (198 : ℚ), (-156 : ℚ)]
def W3 : Fin 9 → ℚ := ![(-473 : ℚ), (-989 : ℚ), (3698 : ℚ), (264 : ℚ), (552 : ℚ), (-2064 : ℚ), (-990 : ℚ), (-2070 : ℚ), (7740 : ℚ)]
def W4 : Fin 9 → ℚ := ![(256 : ℚ), (-544 : ℚ), (512 : ℚ), (-216 : ℚ), (459 : ℚ), (-432 : ℚ), (128 : ℚ), (-272 : ℚ), (256 : ℚ)]
def W5 : Fin 9 → ℚ := ![(-30 : ℚ), (-180 : ℚ), (540 : ℚ), (171 : ℚ), (1026 : ℚ), (-3078 : ℚ), (-204 : ℚ), (-1224 : ℚ), (3672 : ℚ)]
def W6 : Fin 9 → ℚ := ![(704 : ℚ), (120 : ℚ), (-896 : ℚ), (-264 : ℚ), (-45 : ℚ), (336 : ℚ), (704 : ℚ), (120 : ℚ), (-896 : ℚ)]
def W7 : Fin 9 → ℚ := ![(-830 : ℚ), (-500 : ℚ), (1820 : ℚ), (2739 : ℚ), (1650 : ℚ), (-6006 : ℚ), (-2324 : ℚ), (-1400 : ℚ), (5096 : ℚ)]
def W8 : Fin 9 → ℚ := ![(-1748 : ℚ), (2356 : ℚ), (-2052 : ℚ), (92 : ℚ), (-124 : ℚ), (108 : ℚ), (667 : ℚ), (-899 : ℚ), (783 : ℚ)]
def P0 : Fin 9 := ⟨0, by omega⟩
def P1 : Fin 9 := ⟨1, by omega⟩
def P2 : Fin 9 := ⟨3, by omega⟩
def P3 : Fin 9 := ⟨4, by omega⟩
def P4 : Fin 9 := ⟨2, by omega⟩
def P5 : Fin 9 := ⟨5, by omega⟩
def P6 : Fin 9 := ⟨6, by omega⟩
def P7 : Fin 9 := ⟨7, by omega⟩
def P8 : Fin 9 := ⟨8, by omega⟩

def Wfam : Fin 9 → (Fin 9 → ℚ) := ![W0, W1, W2, W3, W4, W5, W6, W7, W8]
def Rfam : Fin 9 → (Fin 9 → ℚ) := ![R0, R1, R2, R3, R4, R5, R6, R7, R8]
def Pfam : Fin 9 → Fin 9 := ![P0, P1, P2, P3, P4, P5, P6, P7, P8]

theorem hdiag : ∀ k : Fin 9, Rfam k (Pfam k) ≠ 0 := by
  intro k
  fin_cases k <;> norm_num [Rfam, Pfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, P0, P1, P2, P3, P4, P5, P6, P7, P8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem RzTable : ∀ (i k : Fin 9), k.val < i.val → Rfam i (Pfam k) = 0 := by
  intro i k hk
  fin_cases i <;> fin_cases k <;>
    (try simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk) <;>
    first | omega | norm_num [Rfam, Pfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, P0, P1, P2, P3, P4, P5, P6, P7, P8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem liR : LinearIndependent ℚ Rfam := by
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
  obtain ⟨k, hkS, hkmin⟩ := S.exists_min_image (fun i => i.val) ⟨m, hmS⟩
  have hmemk : g k ≠ 0 := by
    have hk : k ∈ S := hkS
    simpa [hS] using hk
  have hmin : ∀ i : Fin 9, i.val < k.val → g i = 0 := by
    intro i hi
    by_contra hgi
    have hiS : i ∈ S := by simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; exact hgi
    have hle := hkmin i hiS
    omega
  have hz : ∀ i : Fin 9, i.val > k.val → Rfam i (Pfam k) = 0 :=
    fun i hi => RzTable i k hi
  have hev : (∑ i : Fin 9, g i • Rfam i) (Pfam k) = 0 := by
    rw [hg]
    simp
  have hexp : (∑ i : Fin 9, g i • Rfam i) (Pfam k)
      = ∑ i : Fin 9, g i * Rfam i (Pfam k) :=
    by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp
  rw [hexp] at hev
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)] at hev
  · rw [mul_eq_zero] at hev
    exact hmemk (hev.resolve_right (hdiag k))
  · intro b _ hb
    rcases Nat.lt_trichotomy b.val k.val with hlt | heq | hgt
    · rw [hmin b hlt]; simp
    · exact absurd (Fin.ext heq) hb
    · rw [hz b (by omega)]; simp

theorem cert_grid_span : Submodule.span ℚ (Set.range Rfam) = ⊤ := by
  have hcard : Module.finrank ℚ (Submodule.span ℚ (Set.range Rfam)) = 9 := by
    rw [finrank_span_eq_card liR]; simp
  have htop : Module.finrank ℚ (Fin 9 → ℚ) = 9 := by simp
  exact Submodule.eq_top_of_finrank_eq (by rw [hcard, htop])

theorem Rbridge_0 : Rfam 0 = ((1 / 152 : ℚ)) • W0 := by
  funext i; fin_cases i <;>
    norm_num [Rfam, Wfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, W0, W1, W2, W3, W4,
      W5, W6, W7, W8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
theorem Rbridge_1 : Rfam 1 = ((-19 / 8000 : ℚ)) • W1 + ((-209 / 800 : ℚ)) • R0 := by
  funext i; fin_cases i <;>
    norm_num [Rfam, Wfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, W0, W1, W2, W3, W4,
      W5, W6, W7, W8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
theorem Rbridge_2 : Rfam 2 = ((-8 / 9177 : ℚ)) • W2 + ((-8 / 483 : ℚ)) • R0 := by
  funext i; fin_cases i <;>
    norm_num [Rfam, Wfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, W0, W1, W2, W3, W4,
      W5, W6, W7, W8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
theorem Rbridge_3 : Rfam 3 = ((-19 / 94320 : ℚ)) • W3 + ((-8987 / 94320 : ℚ)) • R0 + ((-430 / 1179 : ℚ)) • R1 + ((-209 / 800 : ℚ)) • R2 := by
  funext i; fin_cases i <;>
    norm_num [Rfam, Wfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, W0, W1, W2, W3, W4,
      W5, W6, W7, W8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
theorem Rbridge_4 : Rfam 4 = ((-5 / 384 : ℚ)) • W4 + ((10 / 3 : ℚ)) • R0 + ((-295 / 228 : ℚ)) • R1 + ((-65311 / 25600 : ℚ)) • R2 + ((-7729 / 2432 : ℚ)) • R3 := by
  funext i; fin_cases i <;>
    norm_num [Rfam, Wfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, W0, W1, W2, W3, W4,
      W5, W6, W7, W8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
theorem Rbridge_5 : Rfam 5 = ((-20 / 2331 : ℚ)) • W5 + ((-200 / 777 : ℚ)) • R0 + ((-1400 / 703 : ℚ)) • R1 + ((-6263 / 41440 : ℚ)) • R2 + ((3360 / 703 : ℚ)) • R3 + ((160 / 777 : ℚ)) • R4 := by
  funext i; fin_cases i <;>
    norm_num [Rfam, Wfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, W0, W1, W2, W3, W4,
      W5, W6, W7, W8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
theorem Rbridge_6 : Rfam 6 = ((-16387707 / 34928740054 : ℚ)) • W6 + ((5768472864 / 17464370027 : ℚ)) • R0 + ((209041590492 / 331823030513 : ℚ)) • R1 + ((5173779364677 / 10747304632000 : ℚ)) • R2 + ((470343578607 / 255248485010 : ℚ)) • R3 + ((55849305456 / 87321850135 : ℚ)) • R4 + ((10471744773 / 34928740054 : ℚ)) • R5 := by
  funext i; fin_cases i <;>
    norm_num [Rfam, Wfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, W0, W1, W2, W3, W4,
      W5, W6, W7, W8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
theorem Rbridge_7 : Rfam 7 = ((-17464370027 / 519757871123232 : ℚ)) • W7 + ((-7247713561205 / 259878935561616 : ℚ)) • R0 + ((-46018615021145 / 705385682238672 : ℚ)) • R1 + ((5862317480073171 / 184802798621593600 : ℚ)) • R2 + ((-1239970271917 / 21656577963468 : ℚ)) • R4 + ((162436105621127 / 1155017491384960 : ℚ)) • R5 + ((-222759174878436755 / 32510075201951476752 : ℚ)) • R6 := by
  funext i; fin_cases i <;>
    norm_num [Rfam, Wfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, W0, W1, W2, W3, W4,
      W5, W6, W7, W8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
theorem Rbridge_8 : Rfam 8 = ((1804714830289 / 5354498117260525 : ℚ)) • W8 + ((3154641523345172 / 5354498117260525 : ℚ)) • R0 + ((245441216919304 / 1070899623452105 : ℚ)) • R1 + ((1563787205160248789 / 4283598493808420000 : ℚ)) • R2 + ((75718615419605284 / 101735464227949975 : ℚ)) • R3 + ((2331691560733388 / 5354498117260525 : ℚ)) • R4 + ((14757153167273153 / 42835984938084200 : ℚ)) • R5 + ((-1827920929444711218571 / 1219662573744330713970 : ℚ)) • R6 + ((-1046460426323651314124884 / 56107761857227586496170505 : ℚ)) • R7 := by
  funext i; fin_cases i <;>
    norm_num [Rfam, Wfam, R0, R1, R2, R3, R4, R5, R6, R7, R8, W0, W1, W2, W3, W4,
      W5, W6, W7, W8, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem Rmem_0 : Rfam 0 ∈ Submodule.span ℚ (Set.range Wfam) := by
  rw [Rbridge_0]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨0, rfl⟩))
theorem Rmem_1 : Rfam 1 ∈ Submodule.span ℚ (Set.range Wfam) := by
  rw [Rbridge_1]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨1, rfl⟩))) (Submodule.smul_mem _ _ Rmem_0)
theorem Rmem_2 : Rfam 2 ∈ Submodule.span ℚ (Set.range Wfam) := by
  rw [Rbridge_2]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨2, rfl⟩))) (Submodule.smul_mem _ _ Rmem_0)
theorem Rmem_3 : Rfam 3 ∈ Submodule.span ℚ (Set.range Wfam) := by
  rw [Rbridge_3]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨3, rfl⟩))) (Submodule.smul_mem _ _ Rmem_0)) (Submodule.smul_mem _ _ Rmem_1)) (Submodule.smul_mem _ _ Rmem_2)
theorem Rmem_4 : Rfam 4 ∈ Submodule.span ℚ (Set.range Wfam) := by
  rw [Rbridge_4]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨4, rfl⟩))) (Submodule.smul_mem _ _ Rmem_0)) (Submodule.smul_mem _ _ Rmem_1)) (Submodule.smul_mem _ _ Rmem_2)) (Submodule.smul_mem _ _ Rmem_3)
theorem Rmem_5 : Rfam 5 ∈ Submodule.span ℚ (Set.range Wfam) := by
  rw [Rbridge_5]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨5, rfl⟩))) (Submodule.smul_mem _ _ Rmem_0)) (Submodule.smul_mem _ _ Rmem_1)) (Submodule.smul_mem _ _ Rmem_2)) (Submodule.smul_mem _ _ Rmem_3)) (Submodule.smul_mem _ _ Rmem_4)
theorem Rmem_6 : Rfam 6 ∈ Submodule.span ℚ (Set.range Wfam) := by
  rw [Rbridge_6]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨6, rfl⟩))) (Submodule.smul_mem _ _ Rmem_0)) (Submodule.smul_mem _ _ Rmem_1)) (Submodule.smul_mem _ _ Rmem_2)) (Submodule.smul_mem _ _ Rmem_3)) (Submodule.smul_mem _ _ Rmem_4)) (Submodule.smul_mem _ _ Rmem_5)
theorem Rmem_7 : Rfam 7 ∈ Submodule.span ℚ (Set.range Wfam) := by
  rw [Rbridge_7]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨7, rfl⟩))) (Submodule.smul_mem _ _ Rmem_0)) (Submodule.smul_mem _ _ Rmem_1)) (Submodule.smul_mem _ _ Rmem_2)) (Submodule.smul_mem _ _ Rmem_4)) (Submodule.smul_mem _ _ Rmem_5)) (Submodule.smul_mem _ _ Rmem_6)
theorem Rmem_8 : Rfam 8 ∈ Submodule.span ℚ (Set.range Wfam) := by
  rw [Rbridge_8]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨8, rfl⟩))) (Submodule.smul_mem _ _ Rmem_0)) (Submodule.smul_mem _ _ Rmem_1)) (Submodule.smul_mem _ _ Rmem_2)) (Submodule.smul_mem _ _ Rmem_3)) (Submodule.smul_mem _ _ Rmem_4)) (Submodule.smul_mem _ _ Rmem_5)) (Submodule.smul_mem _ _ Rmem_6)) (Submodule.smul_mem _ _ Rmem_7)

theorem W_span_top : Submodule.span ℚ (Set.range Wfam) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [<- cert_grid_span]
  rw [Submodule.span_le]
  rintro z ⟨k, rfl⟩
  fin_cases k
  · exact Rmem_0
  · exact Rmem_1
  · exact Rmem_2
  · exact Rmem_3
  · exact Rmem_4
  · exact Rmem_5
  · exact Rmem_6
  · exact Rmem_7
  · exact Rmem_8

end OG.GridCertS10310
