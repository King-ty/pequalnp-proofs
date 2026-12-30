import Mathlib
import PEqualNP.Outside.pnp34f01ea9_words
import PEqualNP.Outside.pnp34f01ea9_fit
import PEqualNP.Outside.pnp34f01ea9_i1

namespace OG.Run

open OG.Words OG.I1 OG.Degen

def runm (A : L → Fin 3 → Fin 3 → ℚ) (x : Fin 3 → ℚ)
    (w : List L) : Fin 3 → ℚ :=
  w.foldl (λ t e i => ∑ j, A e i j * t j) x

theorem runm_nil (A) (x) : runm A x [] = x := rfl

theorem runm_single (A) (x) (e : L) :
    runm A x [e] = fun i => ∑ j, A e i j * x j := rfl

theorem runm_append (A) (x) (w v : List L) :
    runm A x (w ++ v)
      = v.foldl (λ t e i => ∑ j, A e i j * t j) (runm A x w)
    := by rw [runm, List.foldl_append]; rfl

/- Transfer layer ZZ->QQ -/

abbrev qqv (t : Fin 3 → ℤ) : Fin 3 → ℚ := fun i => ((t i) : ℚ)

abbrev qqm (M : Fin 3 → Fin 3 → ℤ) : Fin 3 → Fin 3 → ℚ := fun i j => ((M i j) : ℚ)

theorem dotZ_to_dotQ {a b : Fin 3 → ℤ} :
    (((∑ i, a i * b i) : ℤ) : ℚ)
= ∑ i, ((a i : ℚ ) * (b i : ℚ)) := by
  simp only [Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => by push_cast; ring



/- run/mv glue lemmas for the prepend-diff certificate. -/

theorem runm_cons' (A) (x) (e : L) (w : List L) :
    runm A x (e :: w)
      = runm A (fun i => ∑ j, A e i j * x j) w := rfl

theorem runm_snoc (A) (t) (w : List L) (e : L) :
    runm A t (w ++ [e])
      = fun i => ∑ j, A e i j * runm A t w j := by
  rw [runm_append]; rfl

theorem mv_rank1 (u d r) :
    mv (outerM u d) r
      = fun i => u i * ∑ j, d j * r j := by
  funext i
  simp only [mv, outerM]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/- prepend-diff single certificate. -/

theorem prependD_mem (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (eT eF : L) (u' d : Fin 3 → ℚ) (w : List L)
    (hAx : mv (A eT) x = mv (A eF) x)
    (hB : B eT = B eF + outerM u' d)
    (S : Finset (Fin 3 → Fin 3 → ℚ))
    (m1 : outerM (runm A x ([eT] ++ w))
        (runm B y ([eT] ++ w).reverse) ∈ S)
    (m2 : outerM (runm A x ([eF] ++ w))
        (runm B y ([eF] ++ w).reverse) ∈ S)
    (hne : ∑ j, d j * runm B y w.reverse j ≠ (0 : ℚ)) :
    outerM (runm A x ([eT] ++ w)) u'
      ∈ Submodule.span ℚ (↑S : Set _)
  := by
  have hr1 : runm A x ([eT] ++ w) = runm A (mv (A eT) x) w :=
    runm_cons' A x eT w
  have hr0 : runm A x ([eF] ++ w) = runm A (mv (A eF) x) w :=
    runm_cons' A x eF w
  have hb1 : runm B y ([eT] ++ w).reverse
      = mv (B eT) (runm B y w.reverse) :=
    by simp [List.reverse_cons, runm_snoc]; rfl
  have hb0 : runm B y ([eF] ++ w).reverse
      = mv (B eF) (runm B y w.reverse) :=
    by simp [List.reverse_cons, runm_snoc]; rfl
  set r := runm B y w.reverse with hrdef
  set t := mv (A eT) x with htdef
  have hAx2 : mv (A eF) x = t := hAx.symm
  have e1 : outerM (runm A x ([eT] ++ w)) (runm B y ([eT] ++ w).reverse)
      = outerM (runm A t w) (mv (B eT) r) := by rw [hr1, hb1]
  have e2 : outerM (runm A x ([eF] ++ w)) (runm B y ([eF] ++ w).reverse)
      = outerM (runm A t w) (mv (B eF) r) := by rw [hr0, hb0, hAx2]
  have key : outerM (runm A t w) (mv (B eT) r)
      = outerM (runm A t w) (mv (B eF) r)
        + (∑ j, d j * r j) • outerM (runm A t w) u' :=
  by
    have hmv : mv (B eT) r = mv (B eF) r + mv (outerM u' d) r :=
      by rw [hB]; exact mv_addM _ _ _
    rw [hmv]
    have h1 : outerM (runm A t w)
        (mv (B eF) r + mv (outerM u' d) r)
        = outerM (runm A t w) (mv (B eF) r)
          + outerM (runm A t w) (mv (outerM u' d) r) :=
      by funext i j; simp [outerM]; ring
    rw [h1]
    have h2 : mv (outerM u' d) r
        = fun i => u' i * ∑ j, d j * r j :=
      mv_rank1 u' d r
    rw [h2]
    have h3 : outerM (runm A t w)
        (fun i => u' i * ∑ j, d j * r j)
        = (∑ j, d j * r j) • outerM (runm A t w) u' :=
      by funext i j; simp [outerM]; ring
    rw [h3]
  have F1 : outerM (runm A t w) (mv (B eT) r)
      ∈ Submodule.span ℚ (↑S : Set _) := by
    rw [← e1]
    exact Submodule.subset_span (Finset.mem_coe.mpr m1)
  have F0 : outerM (runm A t w) (mv (B eF) r)
      ∈ Submodule.span ℚ (↑S : Set _) := by
    rw [← e2]
    exact Submodule.subset_span (Finset.mem_coe.mpr m2)
  have hsplit : (∑ j, d j * r j) • outerM (runm A t w) u'
      = outerM (runm A t w) (mv (B eT) r)
        - outerM (runm A t w) (mv (B eF) r) :=
    by rw [key]; ring
  have hne2 : ∑ j, d j * r j ≠ 0 := hne
  have hmem : outerM (runm A x ([eT] ++ w)) u'
      ∈ Submodule.span ℚ (↑S : Set _) := by
    rw [hr1]
    have h1 : (∑ j, d j * r j) • outerM (runm A t w) u'
        ∈ Submodule.span ℚ (↑S : Set _) := by
      rw [hsplit]
      exact Submodule.sub_mem _ F1 F0
    have h2 : outerM (runm A t w) u'
        = (∑ j, d j * r j)⁻¹ • ((∑ j, d j * r j) • outerM (runm A t w) u') := by
      rw [smul_smul, inv_mul_cancel₀ hne2, one_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  exact hmem



/- Degenerate branch (xi=0) assembly, colour 2. -/

set_option maxHeartbeats 8000000 in
theorem degenerate_branch
    (A B : L → Fin 3 → Fin 3 → ℚ)
    (x y : Fin 3 → ℚ)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0
      ↔ Acc w 2)
    (u v u' δ : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (hB : B (some 2, true) = B (some 2, false) + outerM u' δ)
    (hu2 : B (none, true) = B (none, false) + outerM u' v)
    (hxi : ∑ i, v i * x i = 0)
    (hAx : mv (A (some 2, true)) x = mv (A (some 2, false)) x)
    (g1 g2 g3 : Fin 3 → ℚ)
    (hg1 : g1 = runm A x ((([(some 2, true)] : List L) ++ [NF])))
    (hg2 : g2 = runm A x ([(some 2, true)] ++ [(some 0, false)]))
    (hg3 : g3 = runm A x ([(some 2, true)] ++ [(some 1, false)]))
    (ha : mv (A (none, false)) x ∈ Submodule.span ℚ ({g1, g2, g3} : Finset (Fin 3 → ℚ)))
    (hν1 : ∑ j, δ j * runm B y [NF].reverse j ≠ 0)
    (hν2 : ∑ j, δ j * runm B y [(some 0, false)].reverse j ≠ 0)
    (hν3 : ∑ j, δ j * runm B y [(some 1, false)].reverse j ≠ 0) :
    False := by
  classical
  set W3 : Finset (List L) := {[NF], [(some 0, false)], [(some 1, false)]} with hW3def
  set FT : List L → (Fin 3 → Fin 3 → ℚ) :=
    fun w => outerM (runm A x ([(some 2, true)] ++ w))
      (runm B y ([(some 2, true)] ++ w).reverse) with hFTdef
  set FF : List L → (Fin 3 → Fin 3 → ℚ) :=
    fun w => outerM (runm A x ([(some 2, false)] ++ w))
      (runm B y ([(some 2, false)] ++ w).reverse) with hFFdef
  set S : Finset (Fin 3 → Fin 3 → ℚ) :=
    insert (outerM (runm A x [NF]) (runm B y [NF].reverse))
      (insert (FT [NF]) (insert (FF [NF]) (insert (FT [(some 0, false)])
      (insert (FF [(some 0, false)]) (insert (FT [(some 1, false)])
      (insert (FF [(some 1, false)]) ∅)))))) with hSdef
  have hW3rej : ∀ w ∈ W3, ¬ Acc w 2 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with heq | hw2
    · subst heq
      exact nf_rej _ List.mem_cons_self 2
    rcases Finset.mem_insert.mp hw2 with heq | hw3
    · subst heq
      exact single_rej (some 0, false) 2 (by simp)
    · have heq4 := Finset.mem_singleton.mp hw3
      subst heq4
      exact single_rej (some 1, false) 2 (by simp)
  have hwNF : [NF] ∈ W3 := by
    rw [hW3def]; exact Finset.mem_insert_self _ _
  have hw0 : [(some 0, false)] ∈ W3 := by
    rw [hW3def]; simp
  have hw1 : [(some 1, false)] ∈ W3 := by
    rw [hW3def]; simp
  have hrS : ∀ r ∈ S, pair (CofPQ P Q 2) r = 0 := by
    intro r hr
    rw [hSdef] at hr
    rcases Finset.mem_insert.mp hr with heq | hr
    · rw [heq, score_pair P Q 2 (runm A x [NF]) (runm B y [NF].reverse)]
      exact not_not.mp
        (fun hne => (nf_rej _ List.mem_cons_self 2) ((H [NF]).mp hne))
    rcases Finset.mem_insert.mp hr with heq | hr
    · rw [heq]
      have hz := reject_pair_zero P Q 2
        (runm A x (([(some 2, true)] : List L) ++ [NF]))
        (runm B y ((([(some 2, true)] : List L) ++ [NF])).reverse)
        (Words.Acc (([(some 2, true)] : List L) ++ [NF]) 2)
        (H (([(some 2, true)] : List L) ++ [NF]))
        (by intro hacc; exact hW3rej [NF] hwNF (acc_append_right _ _ _ hacc))
      exact hz
    rcases Finset.mem_insert.mp hr with heq | hr
    · rw [heq]
      exact reject_pair_zero P Q 2
        (runm A x (([(some 2, false)] : List L) ++ [NF]))
        (runm B y ((([(some 2, false)] : List L) ++ [NF])).reverse)
        (Words.Acc (([(some 2, false)] : List L) ++ [NF]) 2)
        (H (([(some 2, false)] : List L) ++ [NF]))
        (by intro hacc; exact hW3rej [NF] hwNF (acc_append_right _ _ _ hacc))
    rcases Finset.mem_insert.mp hr with heq | hr
    · rw [heq]
      exact reject_pair_zero P Q 2
        (runm A x (([(some 2, true)] : List L) ++ [(some 0, false)]))
        (runm B y ((([(some 2, true)] : List L) ++ [(some 0, false)])).reverse)
        (Words.Acc (([(some 2, true)] : List L) ++ [(some 0, false)]) 2)
        (H (([(some 2, true)] : List L) ++ [(some 0, false)]))
        (by intro hacc; exact hW3rej [(some 0, false)] hw0 (acc_append_right _ _ _ hacc))
    rcases Finset.mem_insert.mp hr with heq | hr
    · rw [heq]
      exact reject_pair_zero P Q 2
        (runm A x (([(some 2, false)] : List L) ++ [(some 0, false)]))
        (runm B y ((([(some 2, false)] : List L) ++ [(some 0, false)])).reverse)
        (Words.Acc (([(some 2, false)] : List L) ++ [(some 0, false)]) 2)
        (H (([(some 2, false)] : List L) ++ [(some 0, false)]))
        (by intro hacc; exact hW3rej [(some 0, false)] hw0 (acc_append_right _ _ _ hacc))
    rcases Finset.mem_insert.mp hr with heq | hr
    rw [heq]
    exact reject_pair_zero P Q 2
      (runm A x (([(some 2, true)] : List L) ++ [(some 1, false)]))
      (runm B y ((([(some 2, true)] : List L) ++ [(some 1, false)])).reverse)
      (Words.Acc (([(some 2, true)] : List L) ++ [(some 1, false)]) 2)
      (H (([(some 2, true)] : List L) ++ [(some 1, false)]))
      (by intro hacc; exact hW3rej [(some 1, false)] hw1 (acc_append_right _ _ _ hacc))
    have heq2 := Finset.mem_singleton.mp hr
    rw [heq2]
    exact reject_pair_zero P Q 2
      (runm A x (([(some 2, false)] : List L) ++ [(some 1, false)]))
      (runm B y ((([(some 2, false)] : List L) ++ [(some 1, false)])).reverse)
      (Words.Acc (([(some 2, false)] : List L) ++ [(some 1, false)]) 2)
      (H (([(some 2, false)] : List L) ++ [(some 1, false)]))
      (by intro hacc; exact hW3rej [(some 1, false)] hw1 (acc_append_right _ _ _ hacc))
  have m1NF : FT [NF] ∈ S := by
    rw [hSdef]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have m2NF : FF [NF] ∈ S := by
    rw [hSdef]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have m10 : FT [(some 0, false)] ∈ S := by
    rw [hSdef]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have m20 : FF [(some 0, false)] ∈ S := by
    rw [hSdef]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have m11 : FT [(some 1, false)] ∈ S := by
    rw [hSdef]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
  have m21 : FF [(some 1, false)] ∈ S := by
    rw [hSdef]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))

  have hmem1 : outerM (runm A x ([(some 2, true)] ++ [NF])) u'
      ∈ Submodule.span ℚ (↑S : Set _) :=
    prependD_mem A B x y (some 2, true) (some 2, false) u' δ
      [NF] hAx hB S m1NF m2NF hν1
  have hmem2 : outerM (runm A x ([(some 2, true)] ++ [(some 0, false)])) u'
      ∈ Submodule.span ℚ (↑S : Set _) :=
    prependD_mem A B x y (some 2, true) (some 2, false) u' δ
      [(some 0, false)] hAx hB S m10 m20 hν2
  have hmem3 : outerM (runm A x ([(some 2, true)] ++ [(some 1, false)])) u'
      ∈ Submodule.span ℚ (↑S : Set _) :=
    prependD_mem A B x y (some 2, true) (some 2, false) u' δ
      [(some 1, false)] hAx hB S m11 m21 hν3
  have m1 : outer g1 u' ∈ Submodule.span ℚ (↑S : Set _) := by
    rw [hg1]; exact hmem1
  have m2 : outer g2 u' ∈ Submodule.span ℚ (↑S : Set _) := by
    rw [hg2]; exact hmem2
  have m3 : outer g3 u' ∈ Submodule.span ℚ (↑S : Set _) := by
    rw [hg3]; exact hmem3
  have hmem : outerM (mv (A (none, false)) x) u'
      ∈ Submodule.span ℚ (↑S : Set _) :=
    hmem_three ha m1 m2 m3
  have hNFmem : outerM (mv (A (none, false)) x) (mv (B (none, false)) y) ∈ S :=
    Finset.mem_insert_self _ _
  have hNTscore : (∑ k, (∑ i, P 2 k i * runm A x [NT] i)
      * (∑ j, Q 2 k j * runm B y [NT].reverse j)) ≠ 0 :=
    (H [NT]).mpr (nt_acc 2)
  have hsp := score_pair P Q 2 (runm A x [NT]) (runm B y [NT].reverse)
  have hNTne : pair (CofPQ P Q 2) (outerM (mv (A (none, true)) x) (mv (B (none, true)) y)) ≠ 0 := by
    have e1 : runm A x [NT] = mv (A (none, true)) x := rfl
    have e2 : runm B y [NT].reverse = mv (B (none, true)) y := rfl
    rw [e1, e2] at hsp
    exact fun h => hNTscore (hsp.symm.trans h)
  exact xi0_kill (A (none, false)) (A (none, true)) (B (none, false))
    (B (none, true)) (CofPQ P Q 2) u v u' v x y hu hu2 hxi S hrS
    hNFmem hmem hNTne

/- NT-word functional decomposition (generic-branch key identity). -/



theorem ntF_diff (A_NF A_NT B_NF B_NT : Fin 3 → Fin 3 → ℚ)
    (u v u' v' x y : Fin 3 → ℚ)
    (hA : A_NT = A_NF + OG.I1.outerM u v)
    (hB : B_NT = B_NF + OG.I1.outerM u' v') :
    OG.I1.outerM (OG.I1.mv A_NT x) (OG.I1.mv B_NT y)
      = OG.I1.outerM (OG.I1.mv A_NF x) (OG.I1.mv B_NF y)
        + (∑ i, v' i * y i) • OG.I1.outerM (OG.I1.mv A_NF x) u'
        + (∑ i, v i * x i) • OG.I1.outerM u (OG.I1.mv B_NF y)
        + ((∑ i, v i * x i) * (∑ i, v' i * y i)) • OG.I1.outerM u u' := by
  have eA : OG.I1.mv A_NT x = OG.I1.mv A_NF x + (∑ i, v i * x i) • u :=
    by rw [hA, OG.I1.mv_addM, OG.I1.mv_outer]
  have eB : OG.I1.mv B_NT y = OG.I1.mv B_NF y + (∑ i, v' i * y i) • u' :=
    by rw [hB, OG.I1.mv_addM, OG.I1.mv_outer]
  rw [eA, eB]
  funext i j
  simp only [OG.I1.outerM, OG.I1.mv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring


end OG.Run
