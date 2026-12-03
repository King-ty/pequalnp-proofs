import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7572

def valid (L g : Fin 3 → Fin 3 → Bool) : Prop :=
  ∀ (i : Fin 3) (c1 c2 : Fin 3),
    L i c1 = true → L (i + 1) c2 = true → c1 ≠ c2 → g i c1 ≠ g (i + 1) c2

instance (L g : Fin 3 → Fin 3 → Bool) : Decidable (valid L g) := by
  unfold valid
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem finite_cases : ∀ a b c d e f g h i : Bool,
  let L : Fin 3 → Fin 3 → Bool := ![![a,b,c], ![d,e,f], ![g,h,i]]
  ¬ (L 0 0 = true ∧ L 1 1 = true ∧ L 2 2 = true) →
  ¬ (L 0 0 = true ∧ L 1 2 = true ∧ L 2 1 = true) →
  ¬ (L 0 1 = true ∧ L 1 0 = true ∧ L 2 2 = true) →
  ¬ (L 0 1 = true ∧ L 1 2 = true ∧ L 2 0 = true) →
  ¬ (L 0 2 = true ∧ L 1 0 = true ∧ L 2 1 = true) →
  ¬ (L 0 2 = true ∧ L 1 1 = true ∧ L 2 0 = true) →
  valid L (fun j _ => decide (j = 0)) ∨
  valid L (fun j _ => decide (j = 1)) ∨
  valid L (fun j _ => decide (j = 2)) ∨
  valid L (fun _ j => decide (j = 0)) ∨
  valid L (fun _ j => decide (j = 1)) ∨
  valid L (fun _ j => decide (j = 2)) := by decide +kernel

end PEqualNP.Outside.L_lib_7572

theorem PEqualNP.Outside.L_lib_7572 : ∀ L : Fin 3 → Fin 3 → Bool,
  (∀ f : Fin 3 → Fin 3, (∀ i : Fin 3, L i (f i) = true) → ∃ i : Fin 3, f i = f (i + 1)) →
  ∃ g : Fin 3 → Fin 3 → Bool,
    ∀ (i : Fin 3) (c1 c2 : Fin 3),
      L i c1 = true → L (i + 1) c2 = true → c1 ≠ c2 → g i c1 ≠ g (i + 1) c2 := by
  intro L h
  have hn (f : Fin 3 → Fin 3) (hf : ∀ i, f i ≠ f (i + 1)) :
      ¬ (L 0 (f 0) = true ∧ L 1 (f 1) = true ∧ L 2 (f 2) = true) := by
    rintro ⟨a,b,c⟩
    obtain ⟨i,hi⟩ := h f (by intro j; fin_cases j <;> assumption)
    exact hf i hi
  have aux := PEqualNP.Outside.L_lib_7572.finite_cases
    (L 0 0) (L 0 1) (L 0 2) (L 1 0) (L 1 1) (L 1 2) (L 2 0) (L 2 1) (L 2 2)
  have eq : (![![L 0 0,L 0 1,L 0 2], ![L 1 0,L 1 1,L 1 2], ![L 2 0,L 2 1,L 2 2]] :
      Fin 3 → Fin 3 → Bool) = L := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [eq] at aux
  rcases aux
    (hn ![0,1,2] (by decide))
    (hn ![0,2,1] (by decide))
    (hn ![1,0,2] (by decide))
    (hn ![1,2,0] (by decide))
    (hn ![2,0,1] (by decide))
    (hn ![2,1,0] (by decide))
    with h0 | h1 | h2 | h3 | h4 | h5
  · exact ⟨(fun j _ => decide (j = 0)), h0⟩
  · exact ⟨(fun j _ => decide (j = 1)), h1⟩
  · exact ⟨(fun j _ => decide (j = 2)), h2⟩
  · exact ⟨(fun _ j => decide (j = 0)), h3⟩
  · exact ⟨(fun _ j => decide (j = 1)), h4⟩
  · exact ⟨(fun _ j => decide (j = 2)), h5⟩
