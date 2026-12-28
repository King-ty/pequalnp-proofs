import Mathlib

-- Task 34f01ea9b053dc6cd1383b74a003ebbf3512187087925544c31d78fca517d863
-- Statement transcribed verbatim from pack.json (asimfish.mac, certified cut piece 3/3).
-- Skeleton: statement-only compile test. Replace `sorry` with the real proof.

theorem OG.S4d53f400881eda29eea3be0f0225c8cc :
    let I := Fin 3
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
          ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
  sorry
