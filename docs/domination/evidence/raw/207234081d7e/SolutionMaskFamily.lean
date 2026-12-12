module

public import MaskGapFamily

@[expose] public section

namespace PerforatedGridProofFamilySpec
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)}
def shiftCell (d : Int) (p : Cell) : Cell := (p.1+d,p.2)
def shiftSet (d : Int) (V : Finset Cell) : Finset Cell := V.image (shiftCell d)
def copies (n : Nat) : Finset Cell :=
  Nat.rec ∅ (fun k prev => prev ∪ shiftSet (5*(k:Int)) H) n
def graph (V : Finset Cell) : Finset Cell := (V ×ˢ offsets).image refineCell
def feasible (V D : Finset Cell) (ind : Bool) : Prop :=
  D⊆V ∧ (∀ p∈V, ∃ q∈D,p=q ∨ adjacent p q) ∧ (ind=true → independent D)
def minimum (V : Finset Cell) (ind : Bool) (k : Nat) : Prop :=
  (∃ D : Finset Cell,feasible V D ind ∧ D.card=k) ∧
  (∀ D : Finset Cell,feasible V D ind → k≤D.card)
theorem copies_eq (n : Nat) : copies n = PerforatedGridProofMaskComponents.copies n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change copies n ∪ shiftSet (5*(n:Int)) H =
      PerforatedGridProofMaskComponents.copies n ∪ PerforatedGridProofMaskComponents.shiftSet (5*(n:Int)) PerforatedGridProofMaskGap.H
    rw [ih]
    rfl
theorem main (n : Nat) :
    minimum (graph (copies n)) false (19*n) ∧
    minimum (graph (copies n)) true (20*n) := by
  rw [copies_eq]
  exact PerforatedGridProofMaskComponents.exact_family n
#print axioms main
end PerforatedGridProofFamilySpec

end
