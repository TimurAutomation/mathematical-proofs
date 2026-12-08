module

public import ConnectedFrameFinal

@[expose] public section

namespace M11ConnectedFrame
open M11Geometry M11General
theorem main (n : Nat) (hn:1≤n) :
    Frame (family n) 11 (height n) ∧
    (∀ p∈family n, Walk (family n) (0,0) p) ∧
    (family n).card=56*n+22 ∧
    (∃ D : Finset Cell, D⊆block (family n) ∧ dominatesMask (family n) D ∧ D.card≤116*n+46) ∧
    (∀ D : Finset Cell, D⊆block (family n) → dominatesMask (family n) D →
      independent D → 117*n+44-n/2≤D.card) := connected_family n hn
#print axioms main
end M11ConnectedFrame

end
