import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68786

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [5, 2]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [19, 0]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [21, 9]⟩,
    ⟨.and, [20, 22]⟩,
    ⟨.or, [18, 23]⟩,
    ⟨.or, [22, 10]⟩,
    ⟨.and, [19, 25]⟩,
    ⟨.or, [24, 26]⟩], 27⟩

def good (g : Gate) : Bool :=
  (match g.op with
    | .and | .or => true
    | _ => false) && decide (g.inputs.length ≤ 2)

theorem arity : Monotone2 witness := by
  have checked : witness.gates.all good = true := by decide +kernel
  intro g hg
  have h := List.all_eq_true.mp checked g hg
  obtain ⟨op, ins⟩ := g
  cases op <;> simp_all [good, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem earlier : NestedCover.ReadsBack 12 witness := by
  have checked : ∀ j : Fin witness.gates.length,
      (NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_68786

open PEqualNP.Outside.L_meta_68786 in
theorem PEqualNP.Outside.L_meta_68786 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15099623247 (6 * i.val + j.val)) C := by
  refine ⟨witness, arity, earlier, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
