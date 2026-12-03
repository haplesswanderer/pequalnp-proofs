import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_9175 : (let edges : List (Nat × Nat) := [(0,6),(0,7),(0,8),(1,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6)]; let cert := fun (g m : List (Nat × Nat)) (c : List Nat) (k : Nat) => m.all (fun e => g.contains e) && (m.flatMap (fun e => [e.1,e.2])).eraseDups.length == 2*k && m.length == k && c.eraseDups.length == k && c.length == k && g.all (fun e => c.contains e.1 || c.contains e.2); cert edges [(0,8),(1,4),(2,7),(3,5)] [0,2,3,4] 4 = true) := by
  decide +kernel
