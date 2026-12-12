module

public import Geometry

@[expose] public section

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

theorem cells_eq (n : ℕ) : cells n = PerforatedGridProofGeometry.cells n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((cells n) ×ˢ offsets).image refineCell =
      ((PerforatedGridProofGeometry.cells n) ×ˢ PerforatedGridProofGeometry.offsets).image PerforatedGridProofGeometry.refineCell
    rw [ih]
    rfl

theorem dominates_eq (n : ℕ) (D : Finset Cell) :
    dominates n D ↔ PerforatedGridProofGeometry.dominates n D := by
  unfold dominates PerforatedGridProofGeometry.dominates
  rw [cells_eq] <;> rfl

theorem exactMinimum_eq (n k : ℕ) :
    exactMinimum n k ↔ PerforatedGridProofGeometry.exactMinimum n k := by
  unfold exactMinimum PerforatedGridProofGeometry.exactMinimum
  simp only [cells_eq,dominates_eq] <;> rfl

theorem main : ∀ n : ℕ, 2 ≤ n → exactMinimum n (2^(3*n-2)+2) := by
  intro n hn
  exact (exactMinimum_eq _ _).mpr (PerforatedGridProofGeometry.main n hn)

end OMA.S_oeis_a291775

#print axioms OMA.S_oeis_a291775.main

end
