module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
open Finset BigOperators
namespace Myerson

-- Exact worst-case distinct, nonzero permutation support over F3.
public theorem exact_support (n : ℕ) (hn : 6 ≤ n) :
    (∀ A : Fin n → Fin n → ZMod 3,
      (∃ s : ZMod 3, (∀ i, ∑ j,A i j=s) ∧ (∀ j, ∑ i,A i j=s)) →
      ∃ S : Finset (Equiv.Perm (Fin n)), ∃ c : Equiv.Perm (Fin n) → ZMod 3,
        S.card≤(4*n+2)/3 ∧ (∀ σ∈S,c σ≠0) ∧
        ∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0)) ∧
    (∃ A : Fin n → Fin n → ZMod 3,
      (∃ s : ZMod 3, (∀ i, ∑ j,A i j=s) ∧ (∀ j, ∑ i,A i j=s)) ∧
      ∀ (S : Finset (Equiv.Perm (Fin n))) (c : Equiv.Perm (Fin n) → ZMod 3),
        (∀ σ∈S,c σ≠0) →
        (∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0)) →
        (4*n+2)/3≤S.card) := by
  sorry -- independent statement oracle only, not a solution dependency
end Myerson
