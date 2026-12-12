module

public import FrameGapExact

@[expose] public section

namespace PerforatedGridProofFrameSpec
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,2),(1,7),(2,0),(2,2),(2,4),(2,7),(3,0),(3,2),(3,3),(3,4),(3,5),(3,7),(4,0),(4,3),(4,4),(4,7),(5,0),(5,7),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7)}
def graph : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (D : Finset Cell) : Prop := ∀ p∈graph, ∃ q∈D,p=q ∨ adjacent p q
theorem main :
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ D.card=74) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → 74≤D.card) ∧
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ independent D ∧ D.card=75) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → independent D → 75≤D.card) := by
  exact PerforatedGridProofFrameGap.exact_minima
#print axioms main
end PerforatedGridProofFrameSpec

end
