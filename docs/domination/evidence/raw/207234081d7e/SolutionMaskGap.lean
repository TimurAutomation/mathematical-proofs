module

public import MaskGap

@[expose] public section

namespace PerforatedGridProofGapSpec
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(1,0),(1,1),(2,1),(0,2),(1,2),(2,2),(1,3)}
def graph : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (D : Finset Cell) : Prop := ∀ p∈graph, ∃ q∈D,p=q ∨ adjacent p q
theorem main :
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ D.card≤19) ∧
    (∀ E : Finset Cell,E⊆graph → dominates E → independent E → 20≤E.card) := by
  have eq : H=PerforatedGridProofMaskGap.H := by decide +kernel
  change (∃ D : Finset Cell,D⊆PerforatedGridProofGeneral.block H ∧ PerforatedGridProofGeneral.dominatesMask H D ∧ D.card≤19) ∧
    (∀ E : Finset Cell,E⊆PerforatedGridProofGeneral.block H → PerforatedGridProofGeneral.dominatesMask H E → independent E → 20≤E.card)
  rw [eq]
  exact PerforatedGridProofMaskGap.strictGap
#print axioms main
end PerforatedGridProofGapSpec

end
