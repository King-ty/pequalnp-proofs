import PEqualNP.Defs

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_7573 : ∀ {K : Type} [Field K] (s : ℕ) (a b u1 v1 : Fin s → Fin 3),
  (∀ i : Fin s, a i ≠ b i) →
  (∀ i : Fin s, u1 i ≠ a i) →
  (∀ i : Fin s, v1 i ≠ b i) →
  (Matrix.of fun (x y : Fin s → Bool) =>
    if ∀ i : Fin s, (if x i then u1 i else a i) ≠ (if y i then v1 i else b i) then (1 : K) else 0).rank = 2 ^ s := by
  intro K inst s a b u v hab hua hvb
  let m (i : Fin s) (p q : Bool) : K :=
    if (if p then u i else a i) ≠ (if q then v i else b i) then 1 else 0
  let n (i : Fin s) (q r : Bool) : K :=
    if u i = v i then (if q && r then -1 else if q || r then 1 else 0)
    else if q = r then 1 else -m i q r
  have shape : ∀ a b u v : Fin 3, a ≠ b → u ≠ a → v ≠ b →
      (u = v ∧ a ≠ v ∧ u ≠ b) ∨ (u ≠ v ∧ (a = v ∨ u = b)) := by decide
  have step (i : Fin s) (p r : Bool) :
      (∑ q, m i p q * n i q r) = if p = r then 1 else 0 := by
    rw [Fintype.sum_bool]
    rcases shape _ _ _ _ (hab i) (hua i) (hvb i) with ⟨e, h, h'⟩ | ⟨e, h | h⟩
    · have g : v i ≠ b i := hvb i
      cases p <;> cases r <;> simp [n, m, e, h, g, hab i]
    · have g : u i ≠ a i := hua i
      cases p <;> cases r <;> simp [n, m, ← h, g, hab i]
    · have g : b i ≠ v i := (hvb i).symm
      cases p <;> cases r <;> simp [n, m, h, g, hab i]
  let M : Matrix (Fin s → Bool) (Fin s → Bool) K :=
    Matrix.of fun x y => ∏ i, m i (x i) (y i)
  let N : Matrix (Fin s → Bool) (Fin s → Bool) K :=
    Matrix.of fun y z => ∏ i, n i (y i) (z i)
  have hMN : M * N = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N, Matrix.of_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin s => Bool)
      (fun i q => m i (x i) q * n i q (z i))]
    simp only [step, Finset.prod_boole, Finset.mem_univ, forall_const, funext_iff]
  have hr : M.rank = 2 ^ s := by
    have h := Matrix.rank_mul_le_left M N
    rw [hMN, Matrix.rank_one] at h
    simpa [Fintype.card_fun] using le_antisymm (Matrix.rank_le_card_width M) h
  simpa only [M, m, Finset.prod_boole, Finset.mem_univ, forall_const] using hr
