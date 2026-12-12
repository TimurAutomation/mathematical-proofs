module

public import StripIndexed3O
public import StripCert3I

@[expose] public section

namespace PerforatedGridProofStripSpecE
open PerforatedGridProofGeometry

def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
def full (H : Finset Cell) (w h : Nat) : Prop :=
  ∀ x y : Int, (x,y)∈H ↔ 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)
open Classical in
noncomputable def minima (H : Finset Cell) (ind : Bool) (k : Nat) : Finset (Finset Cell) :=
  (graph H).powerset.filter (fun D => dominates H D ∧ (ind=true → independent D) ∧ D.card=k)

def exactCount (H : Finset Cell) (ind : Bool) (k n : Nat) : Prop :=
  (∃ D : Finset Cell,D⊆graph H ∧ dominates H D ∧ (ind=true → independent D) ∧ D.card=k) ∧
  (∀ D : Finset Cell,D⊆graph H → dominates H D → (ind=true → independent D) → k≤D.card) ∧
  (minima H ind k).card=n

theorem main (H : Finset Cell) (h : Nat) (shape : full H 3 h) :
    (9≤h → exactCount H false (6*h+2) 7098) ∧
    (6≤h → exactCount H true (6*h+2) 1152) := by
  exact ⟨fun hh=>PerforatedGridProofStripIndexed3O.original H h hh shape,fun hh=>PerforatedGridProofStripCert3I.original H h hh shape⟩
#print axioms main
end PerforatedGridProofStripSpecE

end
