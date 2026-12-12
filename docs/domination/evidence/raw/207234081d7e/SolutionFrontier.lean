module

public import Frontier

@[expose] public section

namespace PerforatedGridProofFSpec
open PerforatedGridProofGeometry
def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
noncomputable def src (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1-1,p.2)∉H ∧ (p.1,p.2-1)∉H)
noncomputable def dst (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1+1,p.2)∉H ∧ (p.1,p.2+1)∉H)
theorem main (H : Finset Cell) (w h : Nat)
    (hw : 3≤w) (hh : 3≤h)
    (bounds : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (border : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) →
      (x=0 ∨ x=(w:Int)-1 ∨ y=0 ∨ y=(h:Int)-1) → (x,y)∈H)
    (elongated : w+1<h ∨ h+1<w) :
    (∀ D : Finset Cell, D⊆graph H → dominates H D → 2*H.card+2≤D.card) ∧
    ((src H).card+(dst H).card=2 →
      ∃ D : Finset Cell, D⊆graph H ∧ dominates H D ∧ independent D ∧ D.card=2*H.card+2) := by
  constructor
  · intro D hs hd
    exact PerforatedGridProofFrontier.frame_elongated_lower H D w h ⟨hw,hh,bounds,border⟩ elongated hs hd
  · intro he
    exact (PerforatedGridProofFrontier.frame_elongated_exact H w h ⟨hw,hh,bounds,border⟩ elongated he).2

#print axioms main
end PerforatedGridProofFSpec

end
