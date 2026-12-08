module

public import MaskTransfer

@[expose] public section

namespace M11TransferSpec
open M11Geometry M11StripDP M11StripEnum M11StripHistory M11StripPrecompute M11StripTable M11StripRows M11Strip
def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop :=
  ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
def code : Nat → Finset Int → Nat
  | 0, _ => 0
  | W+1, R => (if (W:Int)∈R then 2^W else 0)+code W (R.erase (W:Int))
def row (H : Finset Cell) (w h i : Nat) : Nat :=
  if i<3*h then code (3*w) (rowOf (graph H) (i:Int)) else 0
def phases (H : Finset Cell) (w h : Nat) (ind : Bool) : List Phase :=
  List.ofFn (fun i:Fin (3*h)=>⟨3*w,row H w h i.val,row H w h (i.val+1),ind,0⟩)
def execute : List Phase → Plain → Plain
  | [], t => t
  | p::ps, t => execute ps (optStep p.width p.row p.next p.ind p.norm t)
def solve (H : Finset Cell) (w h : Nat) (ind : Bool) : Score :=
  observe (execute (phases H w h ind) start)
open Classical in
noncomputable def minima (H : Finset Cell) (ind : Bool) (k : Int) : Finset (Finset Cell) :=
  (graph H).powerset.filter (fun D=>dominates H D ∧ (ind=true → independent D) ∧ (D.card:Int)=k)
theorem main (H : Finset Cell) (w h : Nat) (hh:0<h)
    (bounds : ∀ x y : Int,(x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)) (ind : Bool) :
    ∃ k n, solve H w h ind=some (k,n) ∧
      (∃ D : Finset Cell,D⊆graph H ∧ dominates H D ∧ (ind=true → independent D) ∧ (D.card:Int)=k) ∧
      (∀ D : Finset Cell,D⊆graph H → dominates H D → (ind=true → independent D) → k≤(D.card:Int)) ∧
      (minima H ind k).card=n := by
  have codeEq (W : Nat) (R : Finset Int) : code W R=M11MaskTransfer.encodeMask W R := by
    induction W generalizing R with
    | zero => rfl
    | succ W ih => simp only [code,M11MaskTransfer.encodeMask,ih]
  have execEq (ps : List Phase) (t : Plain) : execute ps t=M11MaskTransfer.applyFastPhases ps t := by
    induction ps generalizing t with
    | nil => rfl
    | cons p ps ih => simp only [execute,M11MaskTransfer.applyFastPhases,ih]
  have phEq : phases H w h ind=(M11MaskTransfer.fromMask H w h hh bounds).phases ind := by
    unfold phases M11MaskTransfer.Board.phases
    congr 1
    funext i
    simp only [M11MaskTransfer.Board.phase,M11MaskTransfer.Board.mask,M11MaskTransfer.fromMask,row,codeEq]
    rfl
  have solveEq : solve H w h ind=(M11MaskTransfer.fromMask H w h hh bounds).fastEval ind := by
    unfold solve M11MaskTransfer.Board.fastEval
    rw [execEq,phEq]
  rw [solveEq]
  exact M11MaskTransfer.maskExact H w h hh bounds ind
#print axioms main
end M11TransferSpec

end
