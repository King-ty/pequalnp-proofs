import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135968
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 12]⟩], 15⟩
end PEqualNP.Outside.L_meta_135968

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135968 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 10 ∧ C.depth 6 ≤ 5 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (7641107365077101226 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
  ⟨PEqualNP.Outside.L_meta_135968.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135968.witness],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
       intro j hj
       change j < 10 at hj
       interval_cases j <;> decide,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
