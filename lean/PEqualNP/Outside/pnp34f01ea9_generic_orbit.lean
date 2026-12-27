import Mathlib

/-!
# Generic orbit lemmas (OG.GenericOrbit)

Affine maps on `Fin 3 → ℚ` built from an "affine normal form" (ANF) base
map plus rank-one updates; orbit difference identity and the consequence
that the update direction `u` lies in the span of the orbit whenever the
dual pairing `∑ j, v j * x j` is nonzero.
-/

namespace OG.GenericOrbit

variable (a0 a1 b0 b1 u v x : Fin 3 → ℚ) (h0 : ℚ) (ANF : Fin 3 → Fin 3 → ℚ)

/-- Base affine map given by the matrix `ANF`. -/
def A2F (z : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => ∑ j, ANF i j * z j

/-- Rank-one update of `A2F` in direction `u`, dual vector `v`. -/
def A2T (z : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => A2F ANF z i + u i * (∑ j, v j * z j)

/-- `A2F` plus a rank-one update in direction `a0`, dual vector `b0`. -/
def A1F (z : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => A2F ANF z i + a0 i * (∑ j, b0 j * z j)

/-- `A1F` plus a rank-one update in direction `u`, dual vector `v + h0 • b0`. -/
def A1T (z : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => A1F a0 b0 ANF z i + u i * (∑ j, (v j + h0 * b0 j) * z j)

theorem orbit_diff_2T2F (z : Fin 3 → ℚ) (i : Fin 3) :
    A2T u v ANF z i - A2F ANF z i = u i * (∑ j, v j * z j) := by
  simp [A2T, A2F]

/-- The difference of the two orbit points equals `ξ • u` with `ξ = ∑ j, v j * x j`. -/
theorem orbit_diff_smul (x : Fin 3 → ℚ) :
    A2T u v ANF x - A2F ANF x = (∑ j, v j * x j) • u := by
  funext i
  simp [orbit_diff_2T2F, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_comm]

/-- If `ξ = v·x ≠ 0` and both orbit points span a set, so does `u`. -/
theorem u_in_orbit_span (hξ : ∑ j, v j * x j ≠ 0)
    (hx2F : A2F ANF x ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)))
    (hx2T : A2T u v ANF x ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ))) :
    u ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) := by
  have hdiff : A2T u v ANF x - A2F ANF x ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) := Submodule.sub_mem _ hx2T hx2F
  have hvec : A2T u v ANF x - A2F ANF x = (∑ j, v j * x j) • u := by
    funext i; simp [orbit_diff_2T2F, Pi.smul_apply, mul_comm]
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, v j * x j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hξ, one_smul] at h1
  exact h1

/-- The trivial spanning hypotheses of `u_in_orbit_span` hold automatically. -/
theorem u_in_orbit_span' (hξ : ∑ j, v j * x j ≠ 0) :
    u ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) :=
  u_in_orbit_span u v x ANF hξ
    (Submodule.subset_span (Or.inr rfl))
    (Submodule.subset_span (Or.inl rfl))

/-- Orbit difference identity for the `1F` update. -/
theorem orbit_diff_1F2F (z : Fin 3 → ℚ) :
    A1F a0 b0 ANF z - A2F ANF z = (∑ j, b0 j * z j) • a0 := by
  funext i
  simp [A1F, A2F, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- If `b0·x ≠ 0` then the update direction `a0` lies in the span of the orbit. -/
theorem a0_in_orbit_span (hb0x : ∑ j, b0 j * x j ≠ 0) :
    a0 ∈ Submodule.span ℚ ({A1F a0 b0 ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) := by
  have hdiff : A1F a0 b0 ANF x - A2F ANF x ∈
      Submodule.span ℚ ({A1F a0 b0 ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) :=
    Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl))
  have hvec : A1F a0 b0 ANF x - A2F ANF x = (∑ j, b0 j * x j) • a0 :=
    orbit_diff_1F2F a0 b0 ANF x
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, b0 j * x j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hb0x, one_smul] at h1
  exact h1

/-- The `0F` letter map: `A1F` plus a rank-one update in direction `a1`, dual `b1`. -/
def A0F (a0 a1 b0 b1 : Fin 3 → ℚ) (ANF : Fin 3 → Fin 3 → ℚ) (z : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => A1F a0 b0 ANF z i + a1 i * (∑ j, b1 j * z j)

/-- Orbit difference identity for the `0F` update. -/
theorem orbit_diff_0F1F (z : Fin 3 → ℚ) :
    A0F a0 a1 b0 b1 ANF z - A1F a0 b0 ANF z = (∑ j, b1 j * z j) • a1 := by
  funext i
  simp [A0F, A1F, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- If `b1·x ≠ 0` then the update direction `a1` lies in the span of the orbit. -/
theorem a1_in_orbit_span (hb1x : ∑ j, b1 j * x j ≠ 0) :
    a1 ∈ Submodule.span ℚ ({A0F a0 a1 b0 b1 ANF x, A1F a0 b0 ANF x} : Set (Fin 3 → ℚ)) := by
  have hdiff : A0F a0 a1 b0 b1 ANF x - A1F a0 b0 ANF x ∈
      Submodule.span ℚ ({A0F a0 a1 b0 b1 ANF x, A1F a0 b0 ANF x} : Set (Fin 3 → ℚ)) :=
    Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl))
  have hvec : A0F a0 a1 b0 b1 ANF x - A1F a0 b0 ANF x = (∑ j, b1 j * x j) • a1 :=
    orbit_diff_0F1F a0 a1 b0 b1 ANF x
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, b1 j * x j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hb1x, one_smul] at h1
  exact h1

variable (up vp c0 d0 c1 d1 y : Fin 3 → ℚ) (BNF : Fin 3 → Fin 3 → ℚ)

/-- The `0F` letter map on the B side is the base `BNF` itself. -/
def B0F (z : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => ∑ j, BNF i j * z j

/-- `1F`: rank-one update in direction `c0`, dual `d0`. -/
def B1F (z : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => B0F BNF z i + c0 i * (∑ j, d0 j * z j)

/-- `2F`: `1F` plus a rank-one update in direction `c1`, dual `d1`. -/
def B2F (z : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => B1F c0 d0 BNF z i + c1 i * (∑ j, d1 j * z j)

/-- `0T`: rank-one update of the base in direction `up`, dual `vp`. -/
def B0T (z : Fin 3 → ℚ) : Fin 3 → ℚ := fun i => B0F BNF z i + up i * (∑ j, vp j * z j)

theorem orbit_diff_0T0F (z : Fin 3 → ℚ) :
    B0T up vp BNF z - B0F BNF z = (∑ j, vp j * z j) • up := by
  funext i
  simp [B0T, B0F, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem up_in_orbit_span (hν : ∑ j, vp j * y j ≠ 0) :
    up ∈ Submodule.span ℚ ({B0T up vp BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) := by
  have hdiff : B0T up vp BNF y - B0F BNF y ∈
      Submodule.span ℚ ({B0T up vp BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) :=
    Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl))
  have hvec : B0T up vp BNF y - B0F BNF y = (∑ j, vp j * y j) • up :=
    orbit_diff_0T0F up vp BNF y
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, vp j * y j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hν, one_smul] at h1
  exact h1

theorem orbit_diff_1F0F (z : Fin 3 → ℚ) :
    B1F c0 d0 BNF z - B0F BNF z = (∑ j, d0 j * z j) • c0 := by
  funext i
  simp [B1F, B0F, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem c0_in_orbit_span (hd0y : ∑ j, d0 j * y j ≠ 0) :
    c0 ∈ Submodule.span ℚ ({B1F c0 d0 BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) := by
  have hdiff : B1F c0 d0 BNF y - B0F BNF y ∈
      Submodule.span ℚ ({B1F c0 d0 BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) :=
    Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl))
  have hvec : B1F c0 d0 BNF y - B0F BNF y = (∑ j, d0 j * y j) • c0 :=
    orbit_diff_1F0F c0 d0 BNF y
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, d0 j * y j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hd0y, one_smul] at h1
  exact h1

theorem orbit_diff_2F1F (z : Fin 3 → ℚ) :
    B2F c0 d0 c1 d1 BNF z - B1F c0 d0 BNF z = (∑ j, d1 j * z j) • c1 := by
  funext i
  simp [B2F, B1F, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem c1_in_orbit_span (hd1y : ∑ j, d1 j * y j ≠ 0) :
    c1 ∈ Submodule.span ℚ ({B2F c0 d0 c1 d1 BNF y, B1F c0 d0 BNF y} : Set (Fin 3 → ℚ)) := by
  have hdiff : B2F c0 d0 c1 d1 BNF y - B1F c0 d0 BNF y ∈
      Submodule.span ℚ ({B2F c0 d0 c1 d1 BNF y, B1F c0 d0 BNF y} : Set (Fin 3 → ℚ)) :=
    Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl))
  have hvec : B2F c0 d0 c1 d1 BNF y - B1F c0 d0 BNF y = (∑ j, d1 j * y j) • c1 :=
    orbit_diff_2F1F c0 d0 c1 d1 BNF y
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, d1 j * y j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hd1y, one_smul] at h1
  exact h1

/-! ### Grid lemmas: outerM is bilinear in both arguments. -/

def outerM (a b : Fin 3 → ℚ) : Fin 3 → Fin 3 → ℚ := fun i j => a i * b j
theorem outerM_add_left (a a' b : Fin 3 → ℚ) :
    outerM (a + a') b = outerM a b + outerM a' b := by
  funext i j
  simp only [outerM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem outerM_smul_left (c : ℚ) (a b : Fin 3 → ℚ) :
    outerM (c • a) b = c • outerM a b := by
  funext i j
  simp only [outerM, Pi.smul_apply, smul_eq_mul]
  ring

theorem outerM_add_right (a b b' : Fin 3 → ℚ) :
    outerM a (b + b') = outerM a b + outerM a b' := by
  funext i j
  simp only [outerM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem outerM_smul_right (c : ℚ) (a b : Fin 3 → ℚ) :
    outerM a (c • b) = c • outerM a b := by
  funext i j
  simp only [outerM, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Span-level grid: membership transport through `outerM`. -/

/-- For fixed `b`, `a ↦ outerM a b` is ℚ-linear. -/
def outerML (b : Fin 3 → ℚ) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → Fin 3 → ℚ) where
  toFun a := outerM a b
  map_add' a a' := outerM_add_left a a' b
  map_smul' c a := by simp only [RingHom.id_apply]; exact outerM_smul_left c a b

/-! ### Span-level grid: membership transport through `outerM`. -/

/-- For fixed `b`, `a ↦ outerM a b` transports span membership: if every generator
of the span of `S` maps into `W`, so does the span image of `a`. -/
theorem outerM_span_left {S : Set (Fin 3 → ℚ)} {a b : Fin 3 → ℚ}
    {W : Submodule ℚ (Fin 3 → Fin 3 → ℚ)}
    (ha : a ∈ Submodule.span ℚ S)
    (hgen : ∀ a' ∈ S, outerM a' b ∈ W) :
    outerM a b ∈ W := by
  have h1 : outerM a b ∈ Submodule.map (outerML b) (Submodule.span ℚ S) :=
    Submodule.mem_map.mpr ⟨a, ha, rfl⟩
  have h2 : Submodule.map (outerML b) (Submodule.span ℚ S) ≤ W := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro s hs; exact hgen s hs
  exact h2 h1

/-- For fixed `a`, `b ↦ outerM a b` is ℚ-linear. -/
def outerMR (a : Fin 3 → ℚ) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → Fin 3 → ℚ) where
  toFun b := outerM a b
  map_add' b b' := outerM_add_right a b b'
  map_smul' c b := by simp only [RingHom.id_apply]; exact outerM_smul_right c a b

/-- The two-sided grid: an outer product of two span members lies in the span
    of the pure-tensor grid over the generators. -/
theorem outerM_span_grid {SA SB : Set (Fin 3 → ℚ)} {a b : Fin 3 → ℚ}
    (ha : a ∈ Submodule.span ℚ SA) (hb : b ∈ Submodule.span ℚ SB) :
    outerM a b ∈ Submodule.span ℚ (Set.image2 outerM SA SB) := by
  have hWb : ∀ a' ∈ SA, outerM a' b ∈ Submodule.span ℚ (Set.image2 outerM SA SB) := by
    intro a' ha'
    have hle : Submodule.map (outerMR a') (Submodule.span ℚ SB) ≤
        Submodule.span ℚ (Set.image2 outerM SA SB) := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      intro t ht
      exact Submodule.subset_span (Set.mem_image2_of_mem ha' ht)
    have hm : outerM a' b ∈ Submodule.map (outerMR a') (Submodule.span ℚ SB) :=
      Submodule.mem_map.mpr ⟨b, hb, rfl⟩
    exact hle hm
  exact outerM_span_left ha hWb

/-- Two-generator specialization: if `a` lies in the span of two points, then
    `outerM a b` lies in the span of the two corresponding tensors. -/
theorem outerM_pair_left {a a₁ a₂ b : Fin 3 → ℚ}
    (h : a ∈ Submodule.span ℚ ({a₁, a₂} : Set (Fin 3 → ℚ))) :
    outerM a b ∈ Submodule.span ℚ ({outerM a₁ b, outerM a₂ b} : Set (Fin 3 → Fin 3 → ℚ)) := by
  have hgen : ∀ a' ∈ ({a₁, a₂} : Set (Fin 3 → ℚ)),
      outerM a' b ∈ Submodule.span ℚ ({outerM a₁ b, outerM a₂ b} : Set (Fin 3 → Fin 3 → ℚ)) := by
    intro a' ha'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha'
    rcases ha' with rfl | rfl
    · exact Submodule.subset_span (Or.inl rfl)
    · exact Submodule.subset_span (Or.inr rfl)
  exact outerM_span_left h hgen

/-- Two-generator specialization on the right argument. -/
theorem outerM_pair_right {a b b₁ b₂ : Fin 3 → ℚ}
    (h : b ∈ Submodule.span ℚ ({b₁, b₂} : Set (Fin 3 → ℚ))) :
    outerM a b ∈ Submodule.span ℚ ({outerM a b₁, outerM a b₂} : Set (Fin 3 → Fin 3 → ℚ)) := by
  have hgen : ∀ b' ∈ ({b₁, b₂} : Set (Fin 3 → ℚ)),
      outerM a b' ∈ Submodule.span ℚ ({outerM a b₁, outerM a b₂} : Set (Fin 3 → Fin 3 → ℚ)) := by
    intro b' hb'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb'
    rcases hb' with rfl | rfl
    · exact Submodule.subset_span (Or.inl rfl)
    · exact Submodule.subset_span (Or.inr rfl)
  have hspan : outerM a b ∈ Submodule.map (outerMR a) (Submodule.span ℚ ({b₁, b₂} : Set (Fin 3 → ℚ))) :=
    Submodule.mem_map.mpr ⟨b, h, rfl⟩
  have hle : Submodule.map (outerMR a) (Submodule.span ℚ ({b₁, b₂} : Set (Fin 3 → ℚ))) ≤
      Submodule.span ℚ ({outerM a b₁, outerM a b₂} : Set (Fin 3 → Fin 3 → ℚ)) := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro b' hb'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb'
    rcases hb' with rfl | rfl
    · exact Submodule.subset_span (Or.inl rfl)
    · exact Submodule.subset_span (Or.inr rfl)
  exact hle hspan

/-- Composition: if `a` lies in the span of `{a₁, a₂}` and `b` in the span of
    `{b₁, b₂}`, then `outerM a b` lies in the span of the four corner tensors. -/
theorem outerM_pair_both {a a₁ a₂ b b₁ b₂ : Fin 3 → ℚ}
    (h1 : a ∈ Submodule.span ℚ ({a₁, a₂} : Set (Fin 3 → ℚ)))
    (h2 : b ∈ Submodule.span ℚ ({b₁, b₂} : Set (Fin 3 → ℚ))) :
    outerM a b ∈ Submodule.span ℚ ({outerM a₁ b₁, outerM a₁ b₂, outerM a₂ b₁, outerM a₂ b₂} :
      Set (Fin 3 → Fin 3 → ℚ)) := by
  have hl : outerM a b ∈ Submodule.span ℚ ({outerM a₁ b, outerM a₂ b} : Set (Fin 3 → Fin 3 → ℚ)) :=
    outerM_pair_left h1
  have hle : Submodule.span ℚ ({outerM a₁ b, outerM a₂ b} : Set (Fin 3 → Fin 3 → ℚ)) ≤
      Submodule.span ℚ ({outerM a₁ b₁, outerM a₁ b₂, outerM a₂ b₁, outerM a₂ b₂} : Set (Fin 3 → Fin 3 → ℚ)) := by
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.span_mono (by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)) (outerM_pair_right h2)
    · exact Submodule.span_mono (by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))) (outerM_pair_right h2)
  exact hle hl
/-! ### Nine-tensor grid: if the two direction triples span their ambient
    spaces, the 3×3 pure-tensor grid spans the full matrix space. -/

theorem outerM_grid9_top (u a0 a1 up c0 c1 : Fin 3 → ℚ)
    (hspanA : ∀ x : Fin 3 → ℚ, x ∈ Submodule.span ℚ ({u, a0, a1} : Set (Fin 3 → ℚ)))
    (hspanB : ∀ y : Fin 3 → ℚ, y ∈ Submodule.span ℚ ({up, c0, c1} : Set (Fin 3 → ℚ))) :
    Submodule.span ℚ (Set.range fun p : Fin 3 × Fin 3 =>
      outerM (![u, a0, a1] p.1) (![up, c0, c1] p.2)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro M
  have key : ∀ x y : Fin 3 → ℚ, outerM x y ∈ Submodule.span ℚ (Set.range fun p : Fin 3 × Fin 3 =>
      outerM (![u, a0, a1] p.1) (![up, c0, c1] p.2)) := by
    intro x y
    have hgenU : outerM u y ∈ Submodule.span ℚ (Set.range fun p : Fin 3 × Fin 3 =>
          outerM (![u, a0, a1] p.1) (![up, c0, c1] p.2)) := by
      have hle : Submodule.map (outerMR u) (Submodule.span ℚ ({up, c0, c1} : Set (Fin 3 → ℚ))) ≤
          Submodule.span ℚ (Set.range fun p : Fin 3 × Fin 3 =>
            outerM (![u, a0, a1] p.1) (![up, c0, c1] p.2)) := by
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · exact Submodule.subset_span ⟨(0, 0), rfl⟩
        · exact Submodule.subset_span ⟨(0, 1), rfl⟩
        · exact Submodule.subset_span ⟨(0, 2), rfl⟩
      exact hle (Submodule.mem_map.mpr ⟨y, hspanB y, rfl⟩)
    have hgenA0 : outerM a0 y ∈ Submodule.span ℚ (Set.range fun p : Fin 3 × Fin 3 =>
          outerM (![u, a0, a1] p.1) (![up, c0, c1] p.2)) := by
      have hle : Submodule.map (outerMR a0) (Submodule.span ℚ ({up, c0, c1} : Set (Fin 3 → ℚ))) ≤
          Submodule.span ℚ (Set.range fun p : Fin 3 × Fin 3 =>
            outerM (![u, a0, a1] p.1) (![up, c0, c1] p.2)) := by
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · exact Submodule.subset_span ⟨(1, 0), rfl⟩
        · exact Submodule.subset_span ⟨(1, 1), rfl⟩
        · exact Submodule.subset_span ⟨(1, 2), rfl⟩
      exact hle (Submodule.mem_map.mpr ⟨y, hspanB y, rfl⟩)
    have hgenA1 : outerM a1 y ∈ Submodule.span ℚ (Set.range fun p : Fin 3 × Fin 3 =>
          outerM (![u, a0, a1] p.1) (![up, c0, c1] p.2)) := by
      have hle : Submodule.map (outerMR a1) (Submodule.span ℚ ({up, c0, c1} : Set (Fin 3 → ℚ))) ≤
          Submodule.span ℚ (Set.range fun p : Fin 3 × Fin 3 =>
            outerM (![u, a0, a1] p.1) (![up, c0, c1] p.2)) := by
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl | rfl
        · exact Submodule.subset_span ⟨(2, 0), rfl⟩
        · exact Submodule.subset_span ⟨(2, 1), rfl⟩
        · exact Submodule.subset_span ⟨(2, 2), rfl⟩
      exact hle (Submodule.mem_map.mpr ⟨y, hspanB y, rfl⟩)
    have hgen : ∀ g ∈ ({u, a0, a1} : Set (Fin 3 → ℚ)), outerM g y ∈ Submodule.span ℚ (Set.range fun p : Fin 3 × Fin 3 =>
          outerM (![u, a0, a1] p.1) (![up, c0, c1] p.2)) := by
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact hgenU
      · exact hgenA0
      · exact hgenA1
    exact outerM_span_left (hspanA x) hgen
  have hM : M = ∑ i : Fin 3, outerM (fun a => if a = i then (1:ℚ) else 0)
      (fun j => M i j) := by
    funext a b
    simp [outerM, Finset.sum_ite_eq]
  rw [hM]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact key (fun a => if a = i then (1:ℚ) else 0) (fun j => M i j)

/-- B-side discharge: `up` lies in the span of the two 0-letter orbit points. -/
theorem up_in_orbit_spanB (up vp y : Fin 3 -> ℚ) (BNF : Fin 3 → Fin 3 → ℚ)
    (hν : ∑ j, vp j * y j ≠ 0) :
    up ∈ Submodule.span ℚ ({B0T up vp BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) := by
  have hdiff : B0T up vp BNF y - B0F BNF y ∈
      Submodule.span ℚ ({B0T up vp BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) :=
    Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl))
  have hvec : B0T up vp BNF y - B0F BNF y = (∑ j, vp j * y j) • up := by
    funext i; simp [B0T, B0F, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hvec] at hdiff
  have h1 := Submodule.smul_mem _ (∑ j, vp j * y j)⁻¹ hdiff
  simp only [smul_smul, inv_mul_cancel₀ hν, one_smul] at h1
  exact h1

/-! ### Brick 6: the core6 grid transport under six nonzero pairings. -/

theorem core6_u_up_transport (u a0 a1 b0 b1 v x : Fin 3 → ℚ) (h0 : ℚ)
    (ANF BNF : Fin 3 → Fin 3 → ℚ)
    (up vp y : Fin 3 → ℚ)
    (hξ : ∑ j, v j * x j ≠ 0) (ha0x : ∑ j, b0 j * x j ≠ 0) (hb1x : ∑ j, b1 j * x j ≠ 0)
    (hν : ∑ j, vp j * y j ≠ 0) :
    outerM u up ∈ Submodule.span ℚ (Set.image2 outerM
      ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
      ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ))) := by
  have huA : u ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) :=
    u_in_orbit_span' u v x ANF hξ
  have huSA : u ∈ Submodule.span ℚ ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} :
      Set (Fin 3 → ℚ)) :=
    Submodule.span_mono (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) huA
  have hupB : up ∈ Submodule.span ℚ ({B0T up vp BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) :=
    up_in_orbit_spanB up vp y BNF hν
  have hupSB : up ∈ Submodule.span ℚ ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} :
      Set (Fin 3 → ℚ)) :=
    Submodule.span_mono (by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) hupB
  exact outerM_span_grid huSA hupSB

/-- Brick 6: all nine core6 direction tensors land in the image2 grid span. -/
theorem core6_nine_transport (u a0 a1 b0 b1 v x : Fin 3 → ℚ) (h0 : ℚ)
    (ANF BNF : Fin 3 → Fin 3 → ℚ) (up vp y : Fin 3 → ℚ)
    (hξ : ∑ j, v j * x j ≠ 0) (ha0x : ∑ j, b0 j * x j ≠ 0) (hb1x : ∑ j, b1 j * x j ≠ 0)
    (hν : ∑ j, vp j * y j ≠ 0) (hd0y : ∑ j, d0 j * y j ≠ 0) (hd1y : ∑ j, d1 j * y j ≠ 0) :
    (outerM u up ∈ Submodule.span ℚ (Set.image2 outerM
        ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
        ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ)))) ∧
    (outerM u c0 ∈ Submodule.span ℚ (Set.image2 outerM
        ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
        ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ)))) ∧
    (outerM u c1 ∈ Submodule.span ℚ (Set.image2 outerM
        ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
        ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ)))) ∧
    (outerM a0 up ∈ Submodule.span ℚ (Set.image2 outerM
        ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
        ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ)))) ∧
    (outerM a0 c0 ∈ Submodule.span ℚ (Set.image2 outerM
        ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
        ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ)))) ∧
    (outerM a0 c1 ∈ Submodule.span ℚ (Set.image2 outerM
        ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
        ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ)))) ∧
    (outerM a1 up ∈ Submodule.span ℚ (Set.image2 outerM
        ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
        ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ)))) ∧
    (outerM a1 c0 ∈ Submodule.span ℚ (Set.image2 outerM
        ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
        ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ)))) ∧
    (outerM a1 c1 ∈ Submodule.span ℚ (Set.image2 outerM
        ({A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} : Set (Fin 3 → ℚ))
        ({B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} : Set (Fin 3 → ℚ)))) := by
  set GridA : Set (Fin 3 → ℚ) := {A2F ANF x, A2T u v ANF x, A1F a0 b0 ANF x, A0F a0 a1 b0 b1 ANF x} with hGA
  set GridB : Set (Fin 3 → ℚ) := {B0F BNF y, B0T up vp BNF y, B1F c0 d0 BNF y, B2F c0 d0 c1 d1 BNF y} with hGB
  have huSA : u ∈ Submodule.span ℚ ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) :=
    u_in_orbit_span' u v x ANF hξ
  have ha0A : a0 ∈ Submodule.span ℚ ({A1F a0 b0 ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) :=
    a0_in_orbit_span a0 b0 x ANF ha0x
  have ha1A : a1 ∈ Submodule.span ℚ ({A0F a0 a1 b0 b1 ANF x, A1F a0 b0 ANF x} : Set (Fin 3 → ℚ)) :=
    a1_in_orbit_span a0 a1 b0 b1 x ANF hb1x
  have hupSB : up ∈ Submodule.span ℚ ({B0T up vp BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) :=
    up_in_orbit_spanB up vp y BNF hν
  have hc0SB : c0 ∈ Submodule.span ℚ ({B1F c0 d0 BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) :=
    c0_in_orbit_span c0 d0 y BNF hd0y
  have hc1SB : c1 ∈ Submodule.span ℚ ({B2F c0 d0 c1 d1 BNF y, B1F c0 d0 BNF y} : Set (Fin 3 → ℚ)) :=
    c1_in_orbit_span c0 d0 c1 d1 y BNF hd1y
  have sAu : ({A2T u v ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) ⊆ GridA := by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  have sA0 : ({A1F a0 b0 ANF x, A2F ANF x} : Set (Fin 3 → ℚ)) ⊆ GridA := by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  have sA1 : ({A0F a0 a1 b0 b1 ANF x, A1F a0 b0 ANF x} : Set (Fin 3 → ℚ)) ⊆ GridA := by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  have sBu : ({B0T up vp BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) ⊆ GridB := by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  have sB0 : ({B1F c0 d0 BNF y, B0F BNF y} : Set (Fin 3 → ℚ)) ⊆ GridB := by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  have sB1 : ({B2F c0 d0 c1 d1 BNF y, B1F c0 d0 BNF y} : Set (Fin 3 → ℚ)) ⊆ GridB := by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Submodule.span_mono (Set.image2_subset sAu sBu) (outerM_span_grid huSA hupSB)
  · exact Submodule.span_mono (Set.image2_subset sAu sB0) (outerM_span_grid huSA hc0SB)
  · exact Submodule.span_mono (Set.image2_subset sAu sB1) (outerM_span_grid huSA hc1SB)
  · exact Submodule.span_mono (Set.image2_subset sA0 sBu) (outerM_span_grid ha0A hupSB)
  · exact Submodule.span_mono (Set.image2_subset sA0 sB0) (outerM_span_grid ha0A hc0SB)
  · exact Submodule.span_mono (Set.image2_subset sA0 sB1) (outerM_span_grid ha0A hc1SB)
  · exact Submodule.span_mono (Set.image2_subset sA1 sBu) (outerM_span_grid ha1A hupSB)
  · exact Submodule.span_mono (Set.image2_subset sA1 sB0) (outerM_span_grid ha1A hc0SB)
  · exact Submodule.span_mono (Set.image2_subset sA1 sB1) (outerM_span_grid ha1A hc1SB)
end OG.GenericOrbit
