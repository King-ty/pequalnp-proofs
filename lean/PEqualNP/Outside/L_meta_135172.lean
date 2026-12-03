import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135172
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135172

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135172 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446473843212880440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135172.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135172.witness],
    by decide, by decide +kernel⟩
