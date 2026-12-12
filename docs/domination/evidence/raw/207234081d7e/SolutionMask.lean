module

public import MaskGlobal

@[expose] public section

namespace PerforatedGridProofMaskSpec
open PerforatedGridProofGeometry

def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
noncomputable def src (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1-1,p.2)∉H ∧ (p.1,p.2-1)∉H)
noncomputable def dst (H : Finset Cell) : Finset Cell := by
  classical
  exact H.filter (fun p => (p.1+1,p.2)∉H ∧ (p.1,p.2+1)∉H)
def orient (H : Finset Cell) (w h : Nat) (fx sw : Bool) : Finset Cell :=
  H.image (fun p =>
    let x := if fx then (w:Int)-1-p.1 else p.1
    if sw then (p.2,x) else (x,p.2))
def beforeMissing (H : Finset Cell) (j : Nat) : Prop :=
  let i : Int := (j/2:Nat)
  if j%2=0 then (i,i-1)∉H else (i-1,i+1)∉H
def afterMissing (H : Finset Cell) (j : Nat) : Prop :=
  let i : Int := (j/2:Nat)
  if j%2=0 then (i+1,i)∉H else (i,i+2)∉H
def threshold (H : Finset Cell) (w h : Nat) : Prop :=
  (h=w ∨ h=w+1) ∧
  (∀ i : Nat, i<w → i<h → ((i:Int),(i:Int))∈H ∧
    (i+1<h → ((i:Int),(i:Int)+1)∈H)) ∧
  ∃ k≤w+h-2, ∀ j≤w+h-2, (beforeMissing H j → j≤k) ∧ (afterMissing H j → k≤j)
def feasible (H : Finset Cell) (w h : Nat) : Prop :=
  ∃ fx sw : Bool, threshold (orient H w h fx sw) (if sw then h else w) (if sw then w else h)

open Classical in
theorem main (H : Finset Cell) (w h : Nat)
    (hw : 3≤w) (hh : 3≤h)
    (bounds : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (border : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) →
      (x=0 ∨ x=(w:Int)-1 ∨ y=0 ∨ y=(h:Int)-1) → (x,y)∈H)
    (ext : ∀ fx : Bool, (src (orient H w h fx false)).card=1 ∧
      (dst (orient H w h fx false)).card=1) :
    let n := 2*H.card+(if feasible H w h then 1 else 2)
    (∀ D : Finset Cell, D⊆graph H → dominates H D → n≤D.card) ∧
      ∃ D : Finset Cell, D⊆graph H ∧ dominates H D ∧ independent D ∧ D.card=n := by
  let F : PerforatedGridProofGeneral.Frame H w h := ⟨hw,hh,bounds,border⟩
  have e := PerforatedGridProofMaskClassifier.extrema_count_two H w h F (by
    intro fx
    exact ext fx)
  exact PerforatedGridProofMaskClassifier.all_extrema_exact H w h F e
#print axioms main
end PerforatedGridProofMaskSpec

end
