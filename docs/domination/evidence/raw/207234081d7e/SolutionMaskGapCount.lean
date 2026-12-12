module

public import MaskGapOrdinary

@[expose] public section

namespace PerforatedGridProofGapCountSpec
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(0,2),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)}
def graph : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (D : Finset Cell) : Prop := ∀ p∈graph, ∃ q∈D,p=q ∨ adjacent p q
open Classical in
noncomputable def minima (ind : Bool) (k : Int) : Finset (Finset Cell) :=
  graph.powerset.filter (fun D=>dominates D ∧ (ind=true → independent D) ∧ (D.card:Int)=k)
theorem main :
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ D.card=19) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → 19≤D.card) ∧
    (minima false 19).card=147 ∧
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ independent D ∧ D.card=20) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → independent D → 20≤D.card) ∧
    (minima true 20).card=3834 := by
  obtain ⟨ex,lo,cnt⟩:=PerforatedGridProofMaskGapOrdinary.exactOrdinary
  refine ⟨ex,lo,cnt,?_⟩
  obtain ⟨k,n,cert,⟨D,hs,hd,hi,hk⟩,low,count⟩:=PerforatedGridProofMaskTransfer.maskExact PerforatedGridProofMaskGap.H 3 4 (by decide) PerforatedGridProofMaskGap.bounds true
  change PerforatedGridProofMaskGap.board.fastEval true=some (k,n) at cert
  have eq:(k,n)=(20,3834) := Option.some.inj (cert.symm.trans PerforatedGridProofMaskGap.indValue)
  have hk':k=20 := congrArg Prod.fst eq
  have hn':n=3834 := congrArg Prod.snd eq
  have c' : (PerforatedGridProofMaskTransfer.maskOptima PerforatedGridProofMaskGap.H true 20).card=3834 := by
    rw [←hk',←hn']
    exact count
  exact ⟨⟨D,hs,hd,hi rfl,by omega⟩,fun E hs hd hi=>by have z:=low E hs hd (fun _=>hi); omega,c'⟩
#print axioms main
end PerforatedGridProofGapCountSpec

end
