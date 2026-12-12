module

public import CountGlobal

@[expose] public section

namespace PerforatedGridProofCountSpec
open PerforatedGridProofGeometry
def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
noncomputable def minimaPlusOne (H : Finset Cell) : Finset (Finset Cell) := by
  classical
  exact (graph H).powerset.filter (fun D => dominates H D ∧ independent D ∧ D.card=2*H.card+1)
theorem main (H : Finset Cell) (w h : Nat)
    (hw : 3≤w) (hh : 3≤h)
    (bounds : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (full : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) → (x,y)∈H) :
    (minimaPlusOne H).card =
      if w=h then 4*(w+h-3) else if w=h+1 ∨ h=w+1 then 2*(w+h-3) else 0 := by
  exact PerforatedGridProofCountExact.full_count H w h ⟨hw,hh,bounds,fun x y hx hx' hy hy' _=>full x y hx hx' hy hy'⟩ full
#print axioms main
end PerforatedGridProofCountSpec

end
