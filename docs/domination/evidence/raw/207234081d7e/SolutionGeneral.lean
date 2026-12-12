module

public import Generalization

@[expose] public section

namespace PerforatedGridProofGSpec
open PerforatedGridProofGeometry

def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
noncomputable def src (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1-1,p.2)∉H ∧ (p.1,p.2-1)∉H)
noncomputable def dst (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1+1,p.2)∉H ∧ (p.1,p.2+1)∉H)
def mirror (H : Finset Cell) (h : Nat) : Finset Cell :=
  H.image (fun p => (p.1,(h:Int)-1-p.2))

theorem main (H : Finset Cell) (w h : Nat)
    (hw : 3≤w) (hh : 3≤h)
    (bounds : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (border : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) →
      (x=0 ∨ x=(w:Int)-1 ∨ y=0 ∨ y=(h:Int)-1) → (x,y)∈H)
    (holes : (((1,1):Cell)∉H ∨ ((w:Int)-2,(h:Int)-2)∉H) ∧
             (((w:Int)-2,1)∉H ∨ (1,(h:Int)-2)∉H))
    (extrema : (src H).card+(dst H).card=2 ∨
      (src (mirror H h)).card+(dst (mirror H h)).card=2) :
    (∀ D : Finset Cell, D⊆graph H → dominates H D → 2*H.card+2≤D.card) ∧
    ∃ D : Finset Cell, D⊆graph H ∧ dominates H D ∧ independent D ∧ D.card=2*H.card+2 := by
  exact PerforatedGridProofGeneral.frame_exact_either H w h ⟨hw,hh,bounds,border⟩ holes extrema

#print axioms main
end PerforatedGridProofGSpec

end
