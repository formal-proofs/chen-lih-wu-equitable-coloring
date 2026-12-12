module

public import Comparator
import Certificate.Proof

namespace ChenLihWu

open Certificate

/-- The Chen–Lih–Wu equitable coloring conjecture. -/
public theorem equitable_coloring : Conjecture := by
  classical
  intro k hk V inst G hc hd hK hB
  by_contra hbad
  let F : FiniteGraph := ⟨V,inst,G⟩
  have ha : Admissible k F := Admissible.connected F hc hd hK hB
  have hb : ¬ F.Equitable k := hbad
  obtain ⟨s,e,hdiv⟩ := bad_divisible (by omega) ha hb
  obtain ⟨j,t,H,hmin⟩ := minimal_exists ⟨k,s,e,hk,hdiv⟩
  exact no_minimal_counterexample hmin

end ChenLihWu
