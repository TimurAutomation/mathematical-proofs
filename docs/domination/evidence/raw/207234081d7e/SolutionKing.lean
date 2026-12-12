module

public import KingExact

@[expose] public section

namespace PerforatedGridProofKingSpec
open PerforatedGridProofGeometry

def touches (p q : Cell) : Prop :=
  (p.1≤q.1+1 ∧ q.1≤p.1+1) ∧ (p.2≤q.2+1 ∧ q.2≤p.2+1)
def dominates (G D : Finset Cell) : Prop := ∀ p∈G,∃ q∈D,touches p q
def separated (D : Finset Cell) : Prop := ∀ p∈D,∀ q∈D,p≠q → ¬touches p q
open Classical in
noncomputable def optima (G : Finset Cell) (h : Nat) : Finset (Finset Cell) :=
  G.powerset.filter (fun D=>dominates G D ∧ D.card=h+1)

theorem main (h : Nat) (hh:0<h) (G : Finset Cell)
    (shape:∀ x y : Int,(x,y)∈G ↔ 0≤x ∧ x<3 ∧ 0≤y ∧ y<3*(h:Int) ∧ ¬(x=1 ∧ y%3=1)) :
    (∃ D : Finset Cell,D⊆G ∧ dominates G D ∧ separated D ∧ D.card=h+1) ∧
    (∀ D : Finset Cell,D⊆G → dominates G D → h+1≤D.card) ∧
    (∀ D∈optima G h,separated D) ∧ (optima G h).card=max 2 h := by
  have e:G=PerforatedGridProofKing.V h := by
    ext p
    rcases p with ⟨x,y⟩
    rw [shape,PerforatedGridProofKing.V_mem]
  subst G
  exact PerforatedGridProofKing.exact_king h hh
#print axioms main
end PerforatedGridProofKingSpec

end
