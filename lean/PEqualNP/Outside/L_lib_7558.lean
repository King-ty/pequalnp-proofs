import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7558
open scoped Fin.CommRing

set_option maxHeartbeats 1000000 in
theorem cycle {R : Type} [CommRing R] (k : ℕ) (t : Fin (2 * k + 3) → R) (U : R)
    (hs : ∀ i, U * t i ^ 2 = U) :
    U * ∏ i, (t i - t (i + 1)) = 0 := by
  let D := fun i : Fin (2 * k + 3) => t i - t (i + 1)
  let S : Finset (Fin (2 * k + 3)) := Finset.univ.erase 0
  let P := U * ∏ j ∈ S, D j
  have he (i : Fin (2 * k + 3)) (hi : i ≠ 0) : P * t (i + 1) = -(P * t i) := by
    obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem D (show i ∈ S by simp [S, hi])
    change U * (∏ j ∈ S, D j) * _ = -(U * (∏ j ∈ S, D j) * _)
    rw [ha]
    unfold D
    linear_combination a * (hs i) - a * (hs (i + 1))
  have tr (n : ℕ) (hn : 0 < n) (hl : n < 2 * k + 3) :
      P * t (Nat.cast (n + 1)) = -(P * t (Nat.cast n)) := by
    rw [Nat.cast_add, Nat.cast_one]
    apply he
    intro h
    have e := congrArg Fin.val h
    rw [Fin.val_natCast, Nat.mod_eq_of_lt hl, Fin.val_zero] at e
    omega
  have path (m : ℕ) (hm : m ≤ k + 1) : P * t (Nat.cast (2 * m + 1)) = P * t 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega,
        tr _ (by omega) (by omega), tr _ (by omega) (by omega), neg_neg]
      exact ih (by omega)
  have e := path (k+1) le_rfl
  have hzero : ((Nat.cast (2 * (k+1) + 1) : Fin (2 * k + 3))) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast, show 2 * (k+1) + 1 = 2 * k + 3 by omega, Nat.mod_self, Fin.val_zero]
  rw [hzero] at e
  change U * (∏ i, D i) = 0
  rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ 0), mul_left_comm]
  change D 0 * (U * (∏ j ∈ S, D j)) = 0
  change (t 0 - t (0+1)) * P = 0
  rw [zero_add, mul_comm, mul_sub, e, sub_self]

set_option maxHeartbeats 2000000 in
theorem vanish {R : Type} [CommRing R] (k : ℕ) (u w : Fin (2 * k + 3) → R)
    (hu : ∀ i, u i ^ 3 - u i = 0) (hw : ∀ i, w i ^ 3 - w i = 0) :
    ∏ i, u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1)) = 0 := by
  let t := fun i => w i + (1 - w i ^ 2) * u i
  let q := fun i => w i * u i + w (i+1) * u (i+1) - w i * w (i+1) -
      u i * u (i+1) * w i ^ 2 * w (i+1) ^ 2
  have hf (i : Fin (2*k+3)) :
      u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1)) =
        (u i * q i) * (t i - t (i+1)) := by
    unfold q t
    linear_combination
      u i * u i * (u i - w (i+1) + w (i+1)^2 * u (i+1) * (1 - w i * u i)) * (hw i) -
      u i * u (i+1) * (u (i+1) - w i + w i^2 * u i * (1 - w (i+1) * u (i+1))) * (hw (i+1))
  simp_rw [hf]
  rw [Finset.prod_mul_distrib]
  apply cycle k t
  intro i
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem (fun j => u j * q j) (Finset.mem_univ i)
  rw [ha]
  have hi : u i * t i ^ 2 = u i := by
    unfold t
    linear_combination (1 - w i ^ 2)^2 * (hu i) + u i * (w i - 2*u i) * (hw i)
  linear_combination q i * a * hi

end PEqualNP.Outside.L_lib_7558

theorem PEqualNP.Outside.L_lib_7558 : ∀ {R : Type} [CommRing R] (k : ℕ) (u w : Fin (2 * k + 3) → R),
  ∃ (A B : Fin (2 * k + 3) → R),
    Finset.univ.prod (fun i : Fin (2 * k + 3) =>
      u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1))) =
    Finset.univ.sum (fun i : Fin (2 * k + 3) =>
      A i * (w i ^ 3 - w i) + B i * (u i ^ 3 - u i)) := by
  intro R inst k u w
  let W := fun i => w i ^ 3 - w i
  let U := fun i => u i ^ 3 - u i
  let I := Ideal.span (Set.range W) ⊔ Ideal.span (Set.range U)
  let f := Ideal.Quotient.mk I
  have hw (i) : f (w i) ^ 3 - f (w i) = 0 := by
    rw [← map_pow, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show Ideal.span (Set.range W) ≤ I from le_sup_left) (Ideal.subset_span ⟨i, rfl⟩))
  have hu (i) : f (u i) ^ 3 - f (u i) = 0 := by
    rw [← map_pow, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show Ideal.span (Set.range U) ≤ I from le_sup_right) (Ideal.subset_span ⟨i, rfl⟩))
  have h : (∏ i, u i * (w i - w (i + 1)) * (u i - w (i + 1)) * (w i - u (i + 1))) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [map_prod, map_mul, map_sub]
    exact PEqualNP.Outside.L_lib_7558.vanish k (fun i => f (u i)) (fun i => f (w i)) hu hw
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h
  obtain ⟨A, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  obtain ⟨B, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy
  refine ⟨A, B, ?_⟩
  rw [Finset.sum_add_distrib]
  exact hxy.symm.trans (congrArg₂ (· + ·) ha.symm hb.symm)
