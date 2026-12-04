import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145470_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 6]⟩], 9⟩
end PEqualNP.Outside.L_meta_145470_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145470 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920160651074539279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let w := PEqualNP.Outside.L_meta_145470_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_145470_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
