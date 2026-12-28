import Mathlib

namespace OG

-- Rank-1 outer-product witnesses are unique up to scaling: if u*v^T = w*z^T is a
-- nonzero 3x3 integer matrix, then sum(v*x) = 0 <-> sum(z*x) = 0 (integral argument, no division).
theorem sum_zero_iff_of_outer_eq {u v w z x : Fin 3 → ℤ}
    (huv : ∀ i j, u i * v j = w i * z j) (hne : ∃ i j, u i * v j ≠ 0) :
    (∑ i, v i * x i = 0 ↔ ∑ i, z i * x i = 0) := by
  obtain ⟨i0, j0, h0⟩ := hne
  have hu0 : u i0 ≠ 0 := by intro h; apply h0; rw [h]; ring
  have hv0 : v j0 ≠ 0 := by intro h; apply h0; rw [h]; ring
  have hz0 : z j0 ≠ 0 := by intro h; apply h0; rw [huv i0 j0, h]; simp
  have key : ∀ j : Fin 3, v j * z j0 = z j * v j0 := by
    intro j
    have h1 : u i0 * (v j * z j0) = u i0 * (v j0 * z j) := by
      linear_combination (z j0 * huv i0 j - z j * huv i0 j0)
    exact mul_left_cancel₀ hu0 (by rw [mul_comm (v j0) (z j)] at h1; exact h1)
  constructor
  · intro hsum
    have e : (∑ i, v i * x i) * z j0 = (∑ i, z i * x i) * v j0 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_); linear_combination (x i * key i)
    rw [hsum, zero_mul] at e; exact (mul_eq_zero.mp e.symm).resolve_right hv0
  · intro hsum
    have e : (∑ i, z i * x i) * v j0 = (∑ i, v i * x i) * z j0 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_); linear_combination -(x i * key i)
    rw [hsum, zero_mul] at e; exact (mul_eq_zero.mp e.symm).resolve_right hz0

end OG

theorem OG.Split.S4d53f400881eda29eea3be0f0225c8cc :
    (let I := Fin 3
     let V := I → ℤ
     let M := I → I → ℤ
     let L := Option (Fin 3) × Bool
     let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
       ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
       ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
         A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
         A (some c,true) i j = A (some c,false) i j +
           (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
           (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
     let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
     let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
     ¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
       A (none, true) ≠ A (none, false) ∧ B (none, true) ≠ B (none, false) ∧
       fit A ![2,1,0] ![1,1,0] ∧ fit B ![0,1,2] ![0,1,2] ∧
       (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
         ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k) ≠ 0 ↔
           ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧
       ((∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧ ∑ i, v i * x i = 0) ∨
        (∃ u' v' : V, (∀ i j, B (none,true) i j = B (none,false) i j + u' i * v' j) ∧ ∑ i, v' i * y i = 0))) →
    (let I := Fin 3
     let V := I → ℤ
     let M := I → I → ℤ
     let L := Option (Fin 3) × Bool
     let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
       ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
       ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
         A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
         A (some c,true) i j = A (some c,false) i j +
           (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
           (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
     let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
     let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
     ¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
       A (none, true) ≠ A (none, false) ∧ B (none, true) ≠ B (none, false) ∧
       fit A ![2,1,0] ![1,1,0] ∧ fit B ![0,1,2] ![0,1,2] ∧
       (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
         ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k) ≠ 0 ↔
           ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧
       ¬(∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧ ∑ i, v i * x i = 0) ∧
       ¬(∃ u' v' : V, (∀ i j, B (none,true) i j = B (none,false) i j + u' i * v' j) ∧ ∑ i, v' i * y i = 0)) →
    (let I := Fin 3
     let V := I → ℤ
     let M := I → I → ℤ
     let L := Option (Fin 3) × Bool
     let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
       ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
       ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
         A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
         A (some c,true) i j = A (some c,false) i j +
           (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
           (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
     let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
     let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
     ¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
       A (none, true) ≠ A (none, false) ∧ B (none, true) ≠ B (none, false) ∧
       fit A ![2,1,0] ![1,1,0] ∧ fit B ![0,1,2] ![0,1,2] ∧
       ∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → w.length ≤ 3 → ∀ c : Fin 3,
         ((∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w.reverse) k) ≠ 0 ↔
           ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) := by
  intro h1 h2
  intro _ _ _ _ _ _ _
  intro hcond
  obtain ⟨A, B, x, y, P, Q, hbody⟩ := hcond
  obtain ⟨hA, hB, fA, fB, hword⟩ := hbody
  have fA2 := fA
  have fB2 := fB
  obtain ⟨u, v, hNTA, hcA⟩ := fA
  obtain ⟨u', v', hNTB, hcB⟩ := fB
  have hneA : ∃ i j, u i * v j ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hA (by funext i j; rw [hNTA i j, hall i j]; ring)
  have hneB : ∃ i j, u' i * v' j ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hB (by funext i j; rw [hNTB i j, hall i j]; ring)
  by_cases hξ : ∑ i, v i * x i = 0
  · apply h1
    refine ⟨A, B, x, y, P, Q, hA, hB, fA2, fB2, hword, Or.inl ⟨u, v, hNTA, hξ⟩⟩
  · by_cases hν : ∑ i, v' i * y i = 0
    · apply h1
      refine ⟨A, B, x, y, P, Q, hA, hB, fA2, fB2, hword, Or.inr ⟨u', v', hNTB, hν⟩⟩
    · refine (h2 ⟨A, B, x, y, P, Q, hA, hB, fA2, fB2, hword, ?nA, ?nB⟩)
      case nA =>
        rintro ⟨w, z, hwNT, hz⟩
        have hwne : ∃ i j, w i * z j ≠ 0 := by
          by_contra hall; push_neg at hall
          exact hA (by funext i j; rw [hwNT i j, hall i j]; ring)
        exact hξ ((OG.sum_zero_iff_of_outer_eq (u := w) (v := z) (w := u) (z := v) (x := x)
          (fun i j => by linarith [hwNT i j, hNTA i j]) hwne).mp hz)
      case nB =>
        rintro ⟨w, z, hwNT, hz⟩
        have hwne : ∃ i j, w i * z j ≠ 0 := by
          by_contra hall; push_neg at hall
          exact hB (by funext i j; rw [hwNT i j, hall i j]; ring)
        exact hν ((OG.sum_zero_iff_of_outer_eq (u := w) (v := z) (w := u') (z := v') (x := y)
          (fun i j => by linarith [hwNT i j, hNTB i j]) hwne).mp hz)

