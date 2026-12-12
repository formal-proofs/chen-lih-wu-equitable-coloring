module

import Certificate

example : ChenLihWu.Conjecture := ChenLihWu.equitable_coloring

#print axioms ChenLihWu.equitable_coloring

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← Lean.collectAxioms ``ChenLihWu.equitable_coloring do
    unless allowed.contains ax do
      throwError "Unexpected axiom: {ax}"
