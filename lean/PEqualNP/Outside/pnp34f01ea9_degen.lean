import Mathlib

namespace OG.Degen

/- ξ=0 支路的 kill 步（Lean 形式化，无 sorry）。 -/

variable {C : Fin 3 → Fin 3 → ℚ}

def pair (C : Fin 3 → Fin 3 → ℚ) (M : Fin 3 → Fin 3 → ℚ) : ℚ :=
  ∑ i, ∑ j, M i j * C i j

theorem pair_add (C : Fin 3 → Fin 3 → ℚ) (M N : Fin 3 → Fin 3 → ℚ) :
    pair C (M + N) = pair C M + pair C N := by
  simp only [pair, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pair_smul (C : Fin 3 → Fin 3 → ℚ) (k : ℚ) (M : Fin 3 → Fin 3 → ℚ) :
    pair C (k • M) = k * pair C M := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def pairL (C : Fin 3 → Fin 3 → ℚ) : (Fin 3 → Fin 3 → ℚ) →ₗ[ℚ] ℚ where
  toFun := pair C
  map_add' := pair_add C
  map_smul' := fun k M => by rw [pair_smul C, RingHom.id_apply, smul_eq_mul]

theorem kill_of_outer_in_span
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hr : ∀ r ∈ rejects, pair C r = 0)
    (a u' : Fin 3 → ℚ)
    (hmem : (fun i j => a i * u' j) ∈ Submodule.span ℚ rejects)
    (ν : ℚ)
    (F_NF F_NT : Fin 3 → Fin 3 → ℚ)
    (hI1 : F_NT = F_NF + ν • (fun i j => a i * u' j))
    (hNF : pair C F_NF = 0)
    (hNT : pair C F_NT ≠ 0) : False := by
  have key : Submodule.span ℚ rejects ≤ LinearMap.ker (pairL C) := by
    rw [Submodule.span_le]
    intro r hrn
    exact hr r hrn
  have h0 : pair C (fun i j => a i * u' j) = 0 := key hmem
  apply hNT
  have heq : pair C F_NT = pair C F_NF + ν * pair C (fun i j => a i * u' j) := by
    rw [hI1, pair_add C, pair_smul C]
  rw [heq, hNF, h0, mul_zero, add_zero]



end OG.Degen

namespace OG.Degen

/- 退化支路第二引理：reject 泛函若含全部 u⊗v（u∈span gs, v∈span hs），
   则对任意 a∈span gs、u'∈span hs 有 a⊗u'∈S（双线性 + span 双重归纳）。 -/

variable {S : Submodule ℚ (Fin 3 → Fin 3 → ℚ)}

def outer (u v : Fin 3 → ℚ) : Fin 3 → Fin 3 → ℚ := fun i j => u i * v j

theorem outer_add_left (x y v : Fin 3 → ℚ) :
    outer (x + y) v = outer x v + outer y v := by
  funext i j; simp only [outer, Pi.add_apply]; ring

theorem outer_add_right (u v w : Fin 3 → ℚ) :
    outer u (v + w) = outer u v + outer u w := by
  funext i j; simp only [outer, Pi.add_apply]; ring

theorem outer_smul_left (k : ℚ) (x v : Fin 3 → ℚ) :
    outer (k • x) v = k • outer x v := by
  funext i j; simp only [outer, Pi.smul_apply, smul_eq_mul]; ring

theorem outer_smul_right (k : ℚ) (u v : Fin 3 → ℚ) :
    outer u (k • v) = k • outer u v := by
  funext i j; simp only [outer, Pi.smul_apply, smul_eq_mul]; ring

theorem outer_mem_of_gen_span (gs hs : Finset (Fin 3 → ℚ))
    (hgen : ∀ u ∈ gs, ∀ v ∈ hs, outer u v ∈ S)
    {a u' : Fin 3 → ℚ}
    (ha : a ∈ Submodule.span ℚ (↑gs : Set (Fin 3 → ℚ)))
    (hu : u' ∈ Submodule.span ℚ (↑hs : Set (Fin 3 → ℚ))) :
    outer a u' ∈ S := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => outer x y ∈ S)
    (fun x y hx hy => hgen x (Finset.mem_coe.mpr hx) y (Finset.mem_coe.mpr hy)) ?_ ?_ ?_ ?_ ?_ ?_ ha hu
  · intro y _
    have h0 : (outer 0 y : Fin 3 → Fin 3 → ℚ) = 0 := by funext i j; simp [outer]
    rw [h0]; exact Submodule.zero_mem S
  · intro x _
    have h0 : (outer x 0 : Fin 3 → Fin 3 → ℚ) = 0 := by funext i j; simp [outer]
    rw [h0]; exact Submodule.zero_mem S
  · intro x y z _ _ _ h1 h2; rw [outer_add_left]; exact add_mem h1 h2
  · intro x y z _ _ _ h1 h2; rw [outer_add_right]; exact add_mem h1 h2
  · intro r x y _ _ h; rw [outer_smul_left]; exact Submodule.smul_mem _ _ h
  · intro r x y _ _ h; rw [outer_smul_right]; exact Submodule.smul_mem _ _ h

/- generic 支路：reject 泛函张满全空间 ⟹ C_c 配对全零 ⟹ 与空词 accept 矛盾。 -/

theorem generic_kill (C : Fin 3 → Fin 3 → ℚ)
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (hfull : Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) = ⊤)
    (hr : ∀ r ∈ rejects, pair C r = 0)
    (E : Fin 3 → Fin 3 → ℚ) (hE : pair C E ≠ 0) : False := by
  have key : Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) ≤
      LinearMap.ker (pairL C) := by
    rw [Submodule.span_le]
    intro r hrn
    exact hr r hrn
  rw [hfull] at key
  have hE0 : pair C E = 0 := key (Submodule.mem_top : E ∈ ⊤)
  exact hE hE0

/- 张量 span 核心引理：span(gs) 与 span(hs) 的元素的积落在积集的 span 中。
   （退化支路 hgen 的抽象内核：NF-词前缀封闭 ⟹ 每对乘积本身是 reject 泛函。） -/

theorem outer_in_span_products (gs hs : Finset (Fin 3 → ℚ)) {a u' : Fin 3 → ℚ}
    (ha : a ∈ Submodule.span ℚ (↑gs : Set (Fin 3 → ℚ)))
    (hu : u' ∈ Submodule.span ℚ (↑hs : Set (Fin 3 → ℚ))) :
    outer a u' ∈ Submodule.span ℚ
      {p : Fin 3 → Fin 3 → ℚ |
        ∃ g ∈ (↑gs : Set (Fin 3 → ℚ)), ∃ h ∈ (↑hs : Set (Fin 3 → ℚ)), p = outer g h} := by
  refine outer_mem_of_gen_span (S := Submodule.span ℚ
      {p : Fin 3 → Fin 3 → ℚ |
        ∃ g ∈ (↑gs : Set (Fin 3 → ℚ)), ∃ h ∈ (↑hs : Set (Fin 3 → ℚ)), p = outer g h})
    gs hs (fun g hg h hh => Submodule.subset_span (by
      simp only [Set.mem_setOf_eq]
      exact ⟨g, hg, h, hh, rfl⟩)) ha hu

/- hmem 拼装第二步：三词再生系数的 span 传递。无 sorry。 -/

theorem hmem_three {S : Finset (Fin 3 → Fin 3 → ℚ)} {a u' g1 g2 g3 : Fin 3 → ℚ}
    (ha : a ∈ Submodule.span ℚ ({g1, g2, g3} : Finset (Fin 3 → ℚ)))
    (m1 : outer g1 u' ∈ Submodule.span ℚ ↑S)
    (m2 : outer g2 u' ∈ Submodule.span ℚ ↑S)
    (m3 : outer g3 u' ∈ Submodule.span ℚ ↑S) :
    outer a u' ∈ Submodule.span ℚ ↑S := by
  have hu : u' ∈ Submodule.span ℚ ↑({u'} : Finset (Fin 3 → ℚ)) :=
    Submodule.subset_span (by simp)
  refine outer_mem_of_gen_span (S := Submodule.span ℚ ↑S) {g1, g2, g3} {u'} ?_ ha hu
  intro g hg h hh
  obtain rfl := Finset.mem_singleton.mp hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | hg
  · exact m1
  · rcases hg with rfl | rfl
    · exact m2
    · exact m3

end OG.Degen
