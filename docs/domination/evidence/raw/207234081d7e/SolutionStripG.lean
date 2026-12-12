module

public import StripResults
public import StripCert2O
public import StripPump

@[expose] public section

namespace PerforatedGridProofStripSpecG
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

theorem main :
    (∀ (H : Finset Cell) (h : Nat), full H 1 h → 4≤h → exactCount H false (2*h+2) 98) ∧
    (∀ (H : Finset Cell) (h : Nat), full H 1 h → 4≤h → exactCount H true (2*h+2) 18) ∧
    (∀ (H : Finset Cell) (h : Nat), full H 2 h → 7≤h → exactCount H false (4*h+2) 992) ∧
    (∀ (H : Finset Cell) (h : Nat), full H 2 h → 5≤h → exactCount H true (4*h+2) 128) ∧
    (∀ (H : Finset Cell) (h : Nat), full H 4 h → 8≤h →
      2^((h-8)/3) ≤ (minima H false (8*h+2)).card) := by
  refine ⟨fun H h s hh=>PerforatedGridProofStripResults.width_one_ordinary H h hh s,
    fun H h s hh=>PerforatedGridProofStripResults.width_one_independent H h hh s,
    fun H h s hh=>PerforatedGridProofStripCert2O.original H h hh s,
    fun H h s hh=>PerforatedGridProofStripResults.width_two_independent H h hh s,?_⟩
  intro H h s hh
  classical
  have v:=PerforatedGridProofStripGraph.vertices_original H 4 h s
  have eq : (PerforatedGridProofStripFinal.coverSets 4 h false).filter (fun D=>D.card=8*h+2) =
      minima H false (8*h+2) := by
    ext D
    simp only [Finset.mem_filter,PerforatedGridProofStripFinal.mem_coverSets,PerforatedGridProofStripInverse.isCover,v,minima,Finset.mem_powerset]
    change ((D ⊆ graph H ∧ dominates H D ∧ (false = true → independent D)) ∧ D.card=8*h+2) ↔
      (D ⊆ graph H ∧ dominates H D ∧ (false = true → independent D) ∧ D.card=8*h+2)
    tauto
  rw [←eq]
  exact PerforatedGridProofStripPump.growth h hh
#print axioms main
end PerforatedGridProofStripSpecG

end
