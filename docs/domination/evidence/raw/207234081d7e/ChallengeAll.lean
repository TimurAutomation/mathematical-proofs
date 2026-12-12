module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset

/-! Independent statements for all distinct formal targets in the research. The proof holes are intentional; the Solution imports no Challenge. -/

@[expose] public section

namespace PerforatedGridProofGeometry

/-- Integer lattice coordinates. -/
abbrev Cell := Int × Int

/-- The eight cells of a 3 by 3 block with its centre removed. -/
def offsets : Finset Cell :=
  {(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)}

/-- Embed one offset in its coarse block. -/
def refineCell (p : Cell × Cell) : Cell :=
  (3*p.1.1+p.2.1,3*p.1.2+p.2.2)

/-- Ordinary nearest-neighbour adjacency, equivalently Manhattan distance one. -/
def adjacent (p q : Cell) : Prop :=
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

/-- A set of vertices containing no adjacent pair. -/
def independent (D : Finset Cell) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ¬ adjacent p q

/-- Membership in the closed neighbourhood of the second vertex. -/
def hit (p q : Cell) : Prop := p=q ∨ adjacent p q

end PerforatedGridProofGeometry

namespace PerforatedGridProofGeneral
open PerforatedGridProofGeometry

/-- Refine each coarse coordinate by the supplied set of offsets. -/
def layer (H T : Finset Cell) : Finset Cell := (H ×ˢ T).image refineCell

/-- Vertices of the perforated graph associated with the coarse mask. -/
def block (H : Finset Cell) := layer H offsets

/-- Every refined vertex is hit by a chosen vertex; containment in the graph is stated separately. -/
def dominatesMask (H D : Finset Cell) : Prop :=
  ∀ p∈block H, ∃ q∈D, hit p q

/-- A finite mask in a rectangle of coarse width and height at least three, containing every boundary block. -/
structure Frame (H : Finset Cell) (w h : Nat) : Prop where
  wide : 3≤w
  tall : 3≤h
  bounded : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int)
  border : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) →
    (x=0 ∨ x=(w:Int)-1 ∨ y=0 ∨ y=(h:Int)-1) → (x,y)∈H

end PerforatedGridProofGeneral

namespace PerforatedGridProofFrameGap
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,2),(1,7),(2,0),(2,2),(2,4),(2,7),(3,0),(3,2),(3,3),(3,4),(3,5),(3,7),(4,0),(4,3),(4,4),(4,7),(5,0),(5,7),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7)}
end PerforatedGridProofFrameGap

namespace PerforatedGridProofConnectedFrame
open PerforatedGridProofGeometry PerforatedGridProofGeneral
def height (n : Nat) : Nat := 10*n+2
def start (j : Nat) : Int := 2+10*(j:Int)
def move (a b : Int) (p : Cell) : Cell := (p.1+a,p.2+b)
def moved (a b : Int) (S : Finset Cell) : Finset Cell := S.image (move a b)
def row (y : Int) : Finset Cell := (Finset.range 9).image (fun i : Nat => ((i:Int)+1,y))
def col (n : Nat) (x : Int) : Finset Cell := (Finset.range (height n)).image (fun i : Nat => (x,(i:Int)))
def perimeter (n : Nat) : Finset Cell :=
  (col n 0 ∪ col n 10) ∪ (row 0 ∪ row (height n-1 : Nat))
def connectors (n : Nat) : Finset Cell :=
  (Finset.range n).image (fun j => (1,start j+1))
def module (j : Nat) : Finset Cell := moved 2 (start j) PerforatedGridProofFrameGap.H
def modules (n : Nat) : Finset Cell := (Finset.range n).biUnion module
def remainder (n : Nat) : Finset Cell := perimeter n ∪ connectors n
def family (n : Nat) : Finset Cell := remainder n ∪ modules n

inductive Walk (H : Finset Cell) (p : Cell) : Cell → Prop
  | nil : p∈H → Walk H p p
  | step {q r : Cell} : Walk H p q → r∈H → adjacent q r → Walk H p r

theorem main (n : Nat) (hn:1≤n) :
    Frame (family n) 11 (height n) ∧
    (∀ p∈family n, Walk (family n) (0,0) p) ∧
    (family n).card=56*n+22 ∧
    (∃ D : Finset Cell, D⊆block (family n) ∧ dominatesMask (family n) D ∧ D.card≤116*n+46) ∧
    (∀ D : Finset Cell, D⊆block (family n) → dominatesMask (family n) D →
      independent D → 117*n+44-n/2≤D.card) := by
  sorry -- statement-only challenge
end PerforatedGridProofConnectedFrame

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
  sorry -- independent statement oracle only
end PerforatedGridProofCountSpec

namespace PerforatedGridProofFrameSpec
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,0),(1,2),(1,7),(2,0),(2,2),(2,4),(2,7),(3,0),(3,2),(3,3),(3,4),(3,5),(3,7),(4,0),(4,3),(4,4),(4,7),(5,0),(5,7),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6),(6,7)}
def graph : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (D : Finset Cell) : Prop := ∀ p∈graph, ∃ q∈D,p=q ∨ adjacent p q
theorem main :
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ D.card=74) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → 74≤D.card) ∧
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ independent D ∧ D.card=75) ∧
    (∀ D : Finset Cell,D⊆graph → dominates D → independent D → 75≤D.card) := by
  sorry -- statement-only challenge
end PerforatedGridProofFrameSpec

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
  sorry -- statement oracle only; not imported by solution

end PerforatedGridProofFSpec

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
  sorry -- intentional statement oracle, not imported into solution

end PerforatedGridProofGSpec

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
  sorry -- independent challenge statement only
end PerforatedGridProofKingSpec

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
theorem main (n : Nat) :
    minimum (graph (copies n)) false (19*n) ∧
    minimum (graph (copies n)) true (20*n) := by
  sorry -- statement-only challenge
end PerforatedGridProofFamilySpec

namespace PerforatedGridProofGapCountSpec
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
  sorry -- statement-only challenge
end PerforatedGridProofGapCountSpec

namespace PerforatedGridProofGapSpec
open PerforatedGridProofGeometry
def H : Finset Cell := {(0,0),(1,0),(1,1),(2,1),(0,2),(1,2),(2,2),(1,3)}
def graph : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (D : Finset Cell) : Prop := ∀ p∈graph, ∃ q∈D,p=q ∨ adjacent p q
theorem main :
    (∃ D : Finset Cell,D⊆graph ∧ dominates D ∧ D.card≤19) ∧
    (∀ E : Finset Cell,E⊆graph → dominates E → independent E → 20≤E.card) := by
  sorry -- statement-only challenge
end PerforatedGridProofGapSpec

namespace PerforatedGridProofStrip

/-- A minimum cost and its number of attaining choices, or no feasible choice. -/
abbrev Score := Option (Int × Nat)

/-- Combine two independent collections by keeping the smaller cost and adding multiplicities on a tie. -/
def merge (a b : Score) : Score :=
  match a,b with
  | none,b => b
  | a,none => a
  | some (x,n),some (y,m) =>
    if x<y then some (x,n) else if y<x then some (y,m) else some (x,n+m)

end PerforatedGridProofStrip

namespace PerforatedGridProofStripRows

/-- State: previous selected row and vertices that still require coverage. -/
abbrev Key := Nat × Nat

/-- The cost and number of attaining choices for one state. -/
abbrev Val := Int × Nat

/-- Count selected columns in the width-bit row mask. -/
def countBits (width mask : Nat) : Nat :=
  (List.range width).foldl (fun n x => n + (if mask.testBit x then 1 else 0)) 0

end PerforatedGridProofStripRows

namespace PerforatedGridProofStripTable
open PerforatedGridProofStripRows

/-- A dynamic-programming state paired with its minimum cost and count. -/
abbrev Entry := Key × Val

end PerforatedGridProofStripTable

namespace PerforatedGridProofStripDP
open PerforatedGridProofStrip PerforatedGridProofGeometry

/-- Aggregate a list of candidate scores using exact min/count merge. -/
def mergeAll : List Score → Score
  | [] => none
  | a::as => merge a (mergeAll as)

/-- The set of horizontal coordinates of vertices on the specified row. -/
def rowOf (D : Finset Cell) (y : Int) : Finset Int :=
  (D.filter (fun p=>p.2=y)).image Prod.fst

end PerforatedGridProofStripDP

namespace PerforatedGridProofStripBits

/-- Vertices of this row not covered by the current or previous selected row, including horizontal neighbours. -/
def unmetMask (row prev cur : Nat) : Nat :=
  row ^^^ (row &&& (cur ||| (cur<<<1) ||| (cur>>>1) ||| prev))

end PerforatedGridProofStripBits

namespace PerforatedGridProofStripEnum
open PerforatedGridProofStrip PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripDP

/-- Sparse list of state entries. -/
abbrev Plain := List Entry

/-- Insert or merge an entry with an identical state key. -/
def add (t : Plain) (a : Entry) : Plain :=
  match t with
  | [] => [a]
  | b::bs => if a.1=b.1 then
      match merge (some b.2) (some a.2) with
      | some v => (b.1,v)::bs
      | none => b::bs
    else b::add bs a

/-- Initial empty row state of cost zero and one choice. -/
def start : Plain := [((0,0),(0,1))]

/-- Merge the terminal scores with no remaining coverage obligation. -/
def observe (t : Plain) : Score :=
  mergeAll (t.map (fun (k,v)=>if k.2=0 then some v else none))

end PerforatedGridProofStripEnum

namespace PerforatedGridProofStripTrie
open PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum

/-- Binary trie for collecting entries by their encoded state. -/
inductive Trie where
  | empty
  | leaf (xs : Plain)
  | fork (left right : Trie)
  deriving Inhabited

/-- Read the sparse entries from the trie. -/
def flatten : Trie → Plain
  | .empty => []
  | .leaf xs => xs
  | .fork l r => flatten l ++ flatten r

/-- Insert an entry through the bits of its state code, merging equal keys at the leaf. -/
def insert : Nat → Nat → Trie → Entry → Trie
  | 0, _, t, a => .leaf (add (flatten t) a)
  | n+1, code, t, a =>
    let (l,r) := match t with
      | .fork l r => (l,r)
      | _ => (t,.empty)
    if code%2=0 then .fork (insert n (code/2) l a) r
    else .fork l (insert n (code/2) r a)

/-- Encode the pair of row masks as one natural number. -/
def code (W : Nat) (k : Key) : Nat := k.1+2^W*k.2

/-- Insert one state using a fixed twice-width bit depth. -/
def pushTrie (W : Nat) (t : Trie) (a : Entry) : Trie :=
  insert (2*W) (code W a.1) t a

/-- Group candidate entries by state using the binary trie. -/
def pack (W : Nat) (xs : Plain) : Plain :=
  flatten (xs.foldl (pushTrie W) .empty)

end PerforatedGridProofStripTrie

namespace PerforatedGridProofStripHistory

/-- One row transition: width, current and next row masks, independence flag and cost normalization. -/
structure Phase where
  width : Nat
  row : Nat
  next : Nat
  ind : Bool
  norm : Int
  deriving DecidableEq

end PerforatedGridProofStripHistory

namespace PerforatedGridProofStripPrecompute
open PerforatedGridProofStripRows PerforatedGridProofStripTable PerforatedGridProofStripEnum PerforatedGridProofStripTrie

/-- A row selection lies inside available vertices and, when requested, has no horizontal adjacent pair. -/
def allowed (row : Nat) (ind : Bool) (cur : Nat) : Bool :=
  cur &&& row == cur && (!ind || cur &&& (cur <<< 1) == 0)

/-- Enumerate allowed selections with their cardinalities. -/
def opts (W row : Nat) (ind : Bool) : List (Nat × Nat) :=
  ((List.range (2^W)).filter (allowed row ind)).map (fun c=>(c,countBits W c))

/-- Check inherited coverage and independence, then produce next state and cost. -/
def edgeOpt (row next : Nat) (ind : Bool) (norm : Int) (p : Key) (o : Nat × Nat) : Option (Key × Int) :=
  let cur:=o.1
  if p.2 &&& cur == p.2 && (!ind || p.1 &&& cur == 0) then
    let u:=PerforatedGridProofStripBits.unmetMask row p.1 cur
    if u &&& next == u then some ((cur,u),(o.2:Int)-norm) else none
  else none

/-- Enumerate contributions from one current entry across allowed row selections. -/
def optContribution (row next : Nat) (ind : Bool) (norm : Int) (options : List (Nat × Nat)) (a : Entry) : Plain :=
  ((options.filterMap (edgeOpt row next ind norm a.1))).map (fun e=>(e.1,(a.2.1+e.2,a.2.2)))

/-- Perform one optimized row transition with exact min/count aggregation. -/
def optStep (W row next : Nat) (ind : Bool) (norm : Int) (t : Plain) : Plain :=
  let os:=opts W row ind
  pack W (t.flatMap (optContribution row next ind norm os))

end PerforatedGridProofStripPrecompute

namespace PerforatedGridProofTransferSpec
open PerforatedGridProofGeometry PerforatedGridProofStripDP PerforatedGridProofStripEnum PerforatedGridProofStripHistory PerforatedGridProofStripPrecompute PerforatedGridProofStripTable PerforatedGridProofStripRows PerforatedGridProofStrip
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
  sorry -- independent challenge
end PerforatedGridProofTransferSpec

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
  sorry -- statement oracle only; not imported into solution
end PerforatedGridProofMaskSpec

namespace PerforatedGridProofRectSpec
open PerforatedGridProofGeometry
def graph (H : Finset Cell) : Finset Cell := (H ×ˢ offsets).image refineCell
def dominates (H D : Finset Cell) : Prop := ∀ p∈graph H, ∃ q∈D, p=q ∨ adjacent p q
theorem main (H : Finset Cell) (w h : Nat)
    (hw : 3≤w) (hh : 3≤h)
    (bounds : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (full : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) → (x,y)∈H) :
    let k := 2*H.card+(if w≤h+1 ∧ h≤w+1 then 1 else 2)
    (∀ D : Finset Cell, D⊆graph H → dominates H D → k≤D.card) ∧
    ∃ D : Finset Cell, D⊆graph H ∧ dominates H D ∧ independent D ∧ D.card=k := by
  sorry -- statement oracle only
end PerforatedGridProofRectSpec

namespace PerforatedGridProofResidualSpec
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

def good (H : Finset Cell) (w h : Nat) (fx sw : Bool) : Prop :=
  src (orient H w h fx sw)={(0,0)} ∧
  dst (orient H w h fx sw)={((((if sw then h else w):Nat):Int)-1,(((if sw then w else h):Nat):Int)-1)}

def goodFeasible (H : Finset Cell) (w h : Nat) : Prop :=
  ∃ fx sw : Bool, good H w h fx sw ∧
    threshold (orient H w h fx sw) (if sw then h else w) (if sw then w else h)

def exactSize (H : Finset Cell) (k : Nat) : Prop :=
  (∀ D : Finset Cell, D⊆graph H → dominates H D → k≤D.card) ∧
  ∃ D : Finset Cell, D⊆graph H ∧ dominates H D ∧ independent D ∧ D.card=k

theorem main (H : Finset Cell) (w h : Nat)
    (hw : 3≤w) (hh : 3≤h)
    (bounds : ∀ x y : Int, (x,y)∈H → 0≤x ∧ x<(w:Int) ∧ 0≤y ∧ y<(h:Int))
    (border : ∀ x y : Int, 0≤x → x<(w:Int) → 0≤y → y<(h:Int) →
      (x=0 ∨ x=(w:Int)-1 ∨ y=0 ∨ y=(h:Int)-1) → (x,y)∈H) :
    (goodFeasible H w h → exactSize H (2*H.card+1)) ∧
    (¬feasible H w h → (∃ fx sw : Bool, good H w h fx sw) → exactSize H (2*H.card+2)) ∧
    (∀ D : Finset Cell, D⊆graph H → dominates H D →
      ∀ x y : Int, 0<x → x+1<(w:Int) → 0<y → y+1<(h:Int) →
      (x,y)∈H → (x,y-1)∉H → (x-1,y)∉H → (x+1,y)∉H → 2*H.card+2≤D.card) := by
  sorry -- independent challenge statement only
end PerforatedGridProofResidualSpec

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
  sorry -- challenge statement only
end PerforatedGridProofStripSpecE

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
  sorry -- challenge statement only
end PerforatedGridProofStripSpecG

namespace PerforatedGridProofStripSpecG4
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

theorem main (H : Finset Cell) (h : Nat) (shape : full H 4 h) (hh : 7≤h) :
    exactCount H true (8*h+2) 4608 := by
  sorry -- challenge statement only
end PerforatedGridProofStripSpecG4

namespace OMA.S_oeis_a291775

abbrev Cell := ℤ × ℤ

def offsets : Finset Cell :=
  {(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)}

def refineCell (p : Cell × Cell) : Cell :=
  (3*p.1.1+p.2.1,3*p.1.2+p.2.2)

def cells (n : ℕ) : Finset Cell :=
  Nat.rec {(0,0)} (fun _ prev => (prev ×ˢ offsets).image refineCell) n

def adjacent (p q : Cell) : Prop :=
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1)) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

def dominates (n : ℕ) (D : Finset Cell) : Prop :=
  ∀ p ∈ cells n, ∃ q ∈ D, p=q ∨ adjacent p q

def independent (D : Finset Cell) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, ¬ adjacent p q

def exactMinimum (n k : ℕ) : Prop :=
  (∀ D : Finset Cell, D ⊆ cells n → dominates n D → k ≤ D.card) ∧
    ∃ D : Finset Cell, D ⊆ cells n ∧ dominates n D ∧ independent D ∧ D.card=k

theorem main : ∀ n : ℕ, 2 ≤ n → exactMinimum n (2^(3*n-2)+2) := by
  sorry -- intentional statement-only challenge; never imported into Solution

end OMA.S_oeis_a291775

end
