import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158591_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [11, 10]⟩], 12⟩
end PEqualNP.Outside.L_meta_158591_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158591 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297642830568502271 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_158591_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_158591_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
