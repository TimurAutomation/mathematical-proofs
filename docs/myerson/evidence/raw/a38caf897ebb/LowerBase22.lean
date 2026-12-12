module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Int
public import Lean.Elab.Tactic.Omega

open Finset BigOperators
namespace MyersonSupport
set_option maxHeartbeats 300000

-- Weighted Hall, for two finite types and equal row/column totals.
theorem weighted_hall {I J R : Type*} [Fintype I] [Fintype J]
    [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (W : I → J → R) (s : R) (hs : 0 < s)
    (hW : ∀ i j, 0 ≤ W i j)
    (hr : ∀ i, ∑ j, W i j = s)
    (hc : ∀ j, ∑ i, W i j = s) :
    ∃ f : I → J, Function.Injective f ∧ ∀ i, 0 < W i (f i) := by
  classical
  let t (i : I) : Finset J := univ.filter fun j => W i j ≠ 0
  have ht (i : I) : ∑ j ∈ t i, W i j = s := by
    rw [← hr i]
    apply sum_subset (filter_subset _ _)
    intro j _ hj
    simpa [t] using hj
  have hHall (A : Finset I) : A.card ≤ (A.biUnion t).card := by
    have h₁ : ∑ i ∈ A, ∑ j ∈ t i, W i j = (A.card : R)*s := by simp [ht]
    have h₂ : ∑ i, ∑ j ∈ A.biUnion t, W i j = ((A.biUnion t).card : R)*s := by
      rw [sum_comm]
      simp [hc]
    have h : (A.card : R)*s ≤ ((A.biUnion t).card : R)*s := by
      rw [← h₁, ← h₂]
      trans ∑ i ∈ A, ∑ j ∈ A.biUnion t, W i j
      · exact sum_le_sum fun i hi =>
          sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem t hi) (fun j _ _ => hW i j)
      · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
          sum_nonneg fun j _ => hW i j)
    exact_mod_cast (le_of_mul_le_mul_right h hs)
  obtain ⟨f, hf, hf'⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  refine ⟨f,hf,fun i => ?_⟩
  have hz : W i (f i) ≠ 0 := by simpa [t] using hf' i
  exact lt_of_le_of_ne (hW _ _) (Ne.symm hz)

variable {I : Type*} [Fintype I] [DecidableEq I]

@[expose] public def entry (σ : Equiv.Perm I) (i j : I) : ℤ := if σ i = j then 1 else 0

theorem entry_nonneg (σ : Equiv.Perm I) (i j : I) : 0 ≤ entry σ i j := by
  unfold entry
  split <;> norm_num

public theorem entry_row (σ : Equiv.Perm I) (i : I) : ∑ j, entry σ i j = 1 := by
  simp [entry]

public theorem entry_col (σ : Equiv.Perm I) (j : I) : ∑ i, entry σ i j = 1 := by
  have h (i : I) : σ i = j ↔ i = σ.symm j := by
    constructor
    · intro h
      simpa using congrArg σ.symm h
    · intro h
      rw [h, σ.apply_symm_apply]
  simp [entry,h]

-- Each nonnegative integer regular matrix is the sum of exactly k permutations.
theorem regular_decompose (k : ℕ) (A : I → I → ℤ)
    (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j = (k : ℤ))
    (hc : ∀ j, ∑ i, A i j = (k : ℤ)) :
    ∃ L : List (Equiv.Perm I), L.length = k ∧ ∀ i j, (L.map fun σ => entry σ i j).sum = A i j := by
  classical
  induction k generalizing A with
  | zero =>
    refine ⟨[],rfl,fun i j => ?_⟩
    have h := single_le_sum (f := fun j => A i j) (fun j _ => ha i j) (mem_univ j)
    rw [hr i] at h
    simp only [Nat.cast_zero] at h
    simpa using le_antisymm (ha i j) h
  | succ k ih =>
    obtain ⟨f,hf,hpos⟩ := weighted_hall A (↑(k+1) : ℤ) (by positivity) ha hr hc
    let σ : Equiv.Perm I := Equiv.ofBijective f ⟨hf, (Finite.injective_iff_surjective).mp hf⟩
    let B (i j : I) := A i j - entry σ i j
    have hb : ∀ i j, 0 ≤ B i j := by
      intro i j
      by_cases h : σ i = j
      · have hp : 0 < A i j := by
          rw [← h]
          exact hpos i
        simp [B,entry,h]
        omega
      · simp [B,entry,h,ha i j]
    have hbr (i : I) : ∑ j, B i j = (k : ℤ) := by
      simp only [B,sum_sub_distrib,hr,entry_row,Nat.cast_succ]
      omega
    have hbc (j : I) : ∑ i, B i j = (k : ℤ) := by
      simp only [B,sum_sub_distrib,hc,entry_col,Nat.cast_succ]
      omega
    obtain ⟨L,hL,hE⟩ := ih B hb hbr hbc
    refine ⟨σ::L,by simp [hL],fun i j => ?_⟩
    simp only [List.map_cons,List.sum_cons,hE,B]
    omega

-- Exact lower bound using two constant nonzero rows and any signed list.
theorem constant_rows_lower
    (L R : List (Equiv.Perm I)) (u v : I)
    (hu : ∀ j, ((L.map fun σ => entry σ u j).sum -
        (R.map fun σ => entry σ u j).sum)%3 = 1)
    (hv : ∀ j, ((L.map fun σ => entry σ v j).sum -
        (R.map fun σ => entry σ v j).sum)%3 = 2) :
    4*(Fintype.card I : ℤ) ≤ 3*((L.length : ℤ)+(R.length : ℤ)) := by
  have nonneg (T : List (Equiv.Perm I)) (i j : I) :
      0 ≤ (T.map fun σ => entry σ i j).sum := by
    induction T with
    | nil => simp
    | cons σ T ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_nonneg (entry_nonneg σ i j) ih
  have rowsum (T : List (Equiv.Perm I)) (i : I) :
      ∑ j, (T.map fun σ => entry σ i j).sum = (T.length : ℤ) := by
    induction T with
    | nil => simp
    | cons σ T ih =>
      simp [sum_add_distrib,entry_row,ih,add_comm]
  have h1 (j : I) : 2 ≤ 2*(L.map fun σ => entry σ u j).sum +
      (R.map fun σ => entry σ u j).sum := by
    have hL := nonneg L u j
    have hR := nonneg R u j
    specialize hu j
    omega
  have h2 (j : I) : 2 ≤ (L.map fun σ => entry σ v j).sum +
      2*(R.map fun σ => entry σ v j).sum := by
    have hL := nonneg L v j
    have hR := nonneg R v j
    specialize hv j
    omega
  have a := sum_le_sum (s := (univ : Finset I)) (fun j _ => h1 j)
  have b := sum_le_sum (s := (univ : Finset I)) (fun j _ => h2 j)
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,rowsum] at a b
  omega

end MyersonSupport

namespace MyersonSupport
-- Round a fractional assignment of one unit per item to integer quotas.
-- Each item is assigned only to a location with positive fractional weight.
theorem quota_round {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (w : E → V → ℚ) (q : V → ℕ)
    (hw : ∀ e v, 0 ≤ w e v)
    (hr : ∀ e, ∑ v, w e v = 1)
    (hc : ∀ v, ∑ e, w e v = (q v : ℚ)) :
    ∃ f : E → V, (∀ e, 0 < w e (f e)) ∧
      ∀ v, ∑ e, (if f e = v then (1 : ℕ) else 0) = q v := by
  classical
  let W (e : E) (z : Σ v : V, Fin (q v)) := w e z.1 / (q z.1 : ℚ)
  have hz (v : V) (h : q v = 0) (e : E) : w e v = 0 := by
    have hle := single_le_sum (f := fun e => w e v) (fun e _ => hw e v) (mem_univ e)
    rw [hc v, h] at hle
    exact le_antisymm (by simpa using hle) (hw e v)
  have hW (e : E) (z : Σ v : V, Fin (q v)) : 0 ≤ W e z :=
    div_nonneg (hw _ _) (Nat.cast_nonneg _)
  have hrow (e : E) : ∑ z, W e z = 1 := by
    rw [Fintype.sum_sigma]
    rw [← hr e]
    apply sum_congr rfl
    intro v _
    simp only [W, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]
    by_cases h : q v = 0
    · simp [h,hz v h e]
    · have hn : (q v : ℚ) ≠ 0 := by exact_mod_cast h
      rw [mul_comm]
      exact div_mul_cancel₀ _ hn
  have hcol (z : Σ v : V, Fin (q v)) : ∑ e, W e z = 1 := by
    have h : (q z.1 : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt z.2.isLt)
    simp [W,div_eq_mul_inv,← sum_mul,hc,h]
  obtain ⟨g,hg,hpos⟩ := weighted_hall W 1 (by norm_num) hW hrow hcol
  have hcard : Fintype.card E = Fintype.card (Σ v : V, Fin (q v)) := by
    have h : (Fintype.card E : ℚ) = (Fintype.card (Σ v : V, Fin (q v)) : ℚ) := by
      calc
        _ = ∑ e, ∑ z, W e z := by simp [hrow]
        _ = ∑ z, ∑ e, W e z := sum_comm
        _ = _ := by simp [hcol]
    exact_mod_cast h
  have hbij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard⟩
  let eqv := Equiv.ofBijective g hbij
  refine ⟨fun e => (g e).1,fun e => ?_,fun v => ?_⟩
  · have hp := hpos e
    by_contra! hn
    have h := div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg (q (g e).1))
    exact (not_lt_of_ge h) hp
  · have heq := Equiv.sum_comp eqv (fun z : Σ v : V, Fin (q v) => if z.1 = v then (1 : ℕ) else 0)
    change (∑ e, if (g e).1 = v then (1 : ℕ) else 0) = _ at heq
    rw [heq,Fintype.sum_sigma]
    calc
      (∑ x : V, ∑ _ : Fin (q x), if x = v then (1 : ℕ) else 0) =
          ∑ x : V, if x = v then q x else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases h : x = v <;> simp [h]
      _ = q v := by simp

end MyersonSupport

namespace MyersonSupport
-- Binary rounding of fractional arc values preserving every vertex balance.
-- Applied to fractional parts of bounded rational flows.
theorem binary_flow_round {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (src dst : E → V) (x : E → ℚ) (b : V → ℤ)
    (hne : ∀ e, src e ≠ dst e)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hb : ∀ v, (∑ e, if src e = v then x e else 0) -
      (∑ e, if dst e = v then x e else 0) = (b v : ℚ)) :
    ∃ y : E → ℚ, (∀ e, y e = 0 ∨ y e = 1) ∧
      (∀ e, x e = 0 → y e = 0) ∧ (∀ e, x e = 1 → y e = 1) ∧
      ∀ v, (∑ e, if src e = v then y e else 0) -
        (∑ e, if dst e = v then y e else 0) = (b v : ℚ) := by
  classical
  let w (e : E) (v : V) : ℚ :=
    (if src e = v then 1 - x e else 0) + (if dst e = v then x e else 0)
  have hw (e : E) (v : V) : 0 ≤ w e v := by
    unfold w
    apply add_nonneg
    · split <;> linarith [ (hx e).2 ]
    · split <;> linarith [ (hx e).1 ]
  have hr (e : E) : ∑ v, w e v = 1 := by
    simp [w,sum_add_distrib]
  let out (v : V) : ℤ := ∑ e, if src e = v then 1 else 0
  have hc (v : V) : ∑ e, w e v = ((out v - b v : ℤ) : ℚ) := by
    have h (e : E) :
        (if src e = v then 1-x e else 0) =
          (if src e = v then (1:ℚ) else 0) - (if src e = v then x e else 0) := by
      split <;> simp_all
    simp only [w, h, sum_add_distrib, sum_sub_distrib, Int.cast_sub]
    have ho : (∑ e, if src e = v then (1:ℚ) else 0) = (out v : ℚ) := by
      simp [out,Int.cast_sum,apply_ite]
    rw [ho]
    linarith [hb v]
  have hnon (v : V) : 0 ≤ out v - b v := by
    have h : (0:ℚ) ≤ ∑ e, w e v := sum_nonneg fun e _ => hw e v
    rw [hc v] at h
    exact_mod_cast h
  let q (v : V) : ℕ := (out v - b v).toNat
  have hqc (v : V) : ∑ e, w e v = (q v : ℚ) := by
    rw [hc v]
    have h := Int.toNat_of_nonneg (hnon v)
    exact_mod_cast h.symm
  obtain ⟨f,hf,hq⟩ := quota_round w q hw hr hqc
  have hends (e : E) : f e = src e ∨ f e = dst e := by
    by_contra! h
    have hp := hf e
    simp [w, Ne.symm h.1,Ne.symm h.2] at hp
  let y (e : E) : ℚ := if f e = dst e then 1 else 0
  refine ⟨y,fun e => ?_,fun e h => ?_,fun e h => ?_,fun v => ?_⟩
  · by_cases h : f e = dst e <;> simp [y,h]
  · by_contra! hy
    have hfd : f e = dst e := by
      by_contra hn
      simp [y,hn] at hy
    have hp := hf e
    simp [w,hfd,hne e,h] at hp
  · by_contra! hy
    have hfd : f e ≠ dst e := by
      intro hh
      simp [y,hh] at hy
    have hfs := (hends e).resolve_right hfd
    have hp := hf e
    simp [w,hfs,Ne.symm (hne e),h] at hp
  · have he (e : E) :
        (if f e = v then (1:ℚ) else 0) =
          ((if src e = v then (1:ℚ) else 0) - (if src e = v then y e else 0)) +
          (if dst e = v then y e else 0) := by
      rcases hends e with h|h
      · simp [y,h,hne e]
      · simp [y,h]
    have hsum : (∑ e, if f e = v then (1:ℚ) else 0) = (q v : ℚ) := by
      exact_mod_cast hq v
    have hcast : (q v : ℚ) = ((out v - b v : ℤ) : ℚ) := by
      rw [← hqc v,hc v]
    simp only [he,sum_add_distrib,sum_sub_distrib] at hsum
    have ho : (∑ e, if src e = v then (1:ℚ) else 0) = (out v : ℚ) := by
      simp [out,Int.cast_sum,apply_ite]
    rw [ho,hcast,Int.cast_sub] at hsum
    linarith

end MyersonSupport

namespace MyersonSupport
-- An integral lower/upper bracket of width at most one for each arc suffices.
-- Bounds that are equal to the fractional value are preserved exactly.
public theorem integer_flow_round {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (src dst : E → V) (a : E → ℚ) (l : E → ℤ) (b : V → ℤ)
    (hne : ∀ e, src e ≠ dst e)
    (ha : ∀ e, (l e : ℚ) ≤ a e ∧ a e ≤ (l e : ℚ)+1)
    (hb : ∀ v, (∑ e, if src e = v then a e else 0) -
      (∑ e, if dst e = v then a e else 0) = (b v : ℚ)) :
    ∃ z : E → ℤ, (∀ e, z e = l e ∨ z e = l e+1) ∧
      (∀ e, a e = (l e : ℚ) → z e = l e) ∧
      (∀ e, a e = (l e : ℚ)+1 → z e = l e+1) ∧
      ∀ v, (∑ e, if src e = v then z e else 0) -
        (∑ e, if dst e = v then z e else 0) = b v := by
  classical
  let x (e : E) := a e - (l e : ℚ)
  let c (v : V) : ℤ := b v -
      ((∑ e, if src e = v then l e else 0) - (∑ e, if dst e = v then l e else 0))
  have hx (e : E) : 0 ≤ x e ∧ x e ≤ 1 := by
    dsimp [x]
    constructor <;> linarith [(ha e).1,(ha e).2]
  have hxe (t : E → V) (v : V) (e : E) :
      (if t e = v then x e else 0) =
      (if t e = v then a e else 0) - (if t e = v then (l e : ℚ) else 0) := by
    split <;> simp_all [x]
  have hxc (v : V) : (∑ e, if src e = v then x e else 0) -
      (∑ e, if dst e = v then x e else 0) = (c v : ℚ) := by
    simp only [hxe,sum_sub_distrib,c,Int.cast_sub]
    push_cast
    linarith [hb v]
  obtain ⟨y,hy,hy0,hy1,hyb⟩ := binary_flow_round src dst x c hne hx hxc
  let z (e : E) : ℤ := l e + if y e = 1 then 1 else 0
  have hz (e : E) : (z e : ℚ) = (l e : ℚ) + y e := by
    rcases hy e with h|h <;> simp [z,h]
  refine ⟨z,fun e => ?_,fun e h => ?_,fun e h => ?_,fun v => ?_⟩
  · rcases hy e with h|h <;> simp [z,h]
  · have h0 : x e = 0 := by simp [x,h]
    simp [z,hy0 e h0]
  · have h1 : x e = 1 := by dsimp [x]; linarith
    simp [z,hy1 e h1]
  · have h : ((∑ e, if src e = v then z e else 0) : ℚ) -
        ((∑ e, if dst e = v then z e else 0) : ℚ) = (b v : ℚ) := by
      push_cast
      simp only [hz]
      have hh (t : E → V) (e : E) :
          (if t e = v then (l e : ℚ)+y e else 0) =
            (if t e = v then (l e : ℚ) else 0)+(if t e = v then y e else 0) := by
        split <;> simp_all
      simp only [hh,sum_add_distrib]
      have hbal := hyb v
      simp only [c,Int.cast_sub] at hbal
      push_cast at hbal
      linarith
    exact_mod_cast h

-- Equality of a sum of lower bounds forces equality at every index.
theorem saturated_term {I : Type*} [Fintype I]
    (a b : I → ℤ) (h : ∀ i, a i ≤ b i)
    (hs : ∑ i, a i = ∑ i, b i) (i : I) : a i = b i := by
  classical
  have hz : ∑ j, (b j-a j) = 0 := by rw [sum_sub_distrib,hs,sub_self]
  have hle := single_le_sum (f := fun j => b j-a j)
    (fun j _ => sub_nonneg.mpr (h j)) (mem_univ i)
  rw [hz] at hle
  have hi := h i
  omega

theorem one_minimal (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p+2*q=1) : p=1 ∧ q=0 := by omega

end MyersonSupport

namespace MyersonSupport
-- The two-block matrix has residue one within each block, two across blocks.
-- This obstruction is valid for ANY nonnegative integer signed lift.
theorem block_lower {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (u v : I) (hu : u ∈ S) (hv : v ∉ S)
    (hsize : 2*(S.card : ℤ) < (Fintype.card I : ℤ))
    (p q : I → I → ℤ) (P Q : ℤ)
    (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j)
    (hpr : ∀ i, ∑ j, p i j = P) (hpc : ∀ j, ∑ i, p i j = P)
    (hqr : ∀ i, ∑ j, q i j = Q) (hqc : ∀ j, ∑ i, q i j = Q)
    (hres : ∀ i j, (p i j - q i j)%3 =
      if (i ∈ S ↔ j ∈ S) then 1 else 2) :
    4*(Fintype.card I : ℤ)-2*(S.card : ℤ) < 3*(P+Q) := by
  classical
  let a (i : I) : ℤ := if i ∈ S then 1 else 2
  have hsum1 : (∑ i : I, if i ∈ S then (1:ℤ) else 0) = (S.card:ℤ) := by
    rw [← sum_filter]
    simp
  have hsumA : ∑ i, a i = 2*(Fintype.card I : ℤ)-(S.card:ℤ) := by
    have he (i : I) : a i = 2 - (if i ∈ S then (1:ℤ) else 0) := by
      by_cases h : i ∈ S <;> simp [a,h]
    simp only [he,sum_sub_distrib,hsum1,sum_const,card_univ,nsmul_eq_mul]
    omega
  have hpointC (j : I) (hj : j ∉ S) (i : I) : a i ≤ 2*p i j+q i j := by
    have h := hres i j
    have h1 := hp i j
    have h2 := hq i j
    by_cases hi : i ∈ S
    · simp [a,hi,hj] at h ⊢
      omega
    · simp [a,hi,hj] at h ⊢
      omega
  have hpointR (j : I) : a j ≤ p u j+2*q u j := by
    have h := hres u j
    have h1 := hp u j
    have h2 := hq u j
    by_cases hj : j ∈ S
    · simp [a,hu,hj] at h ⊢
      omega
    · simp [a,hu,hj] at h ⊢
      omega
  have hc := sum_le_sum (s := (univ : Finset I)) (fun i _ => hpointC v hv i)
  have hr := sum_le_sum (s := (univ : Finset I)) (fun j _ => hpointR j)
  simp only [hsumA,sum_add_distrib,← mul_sum,hpc,hqc,hpr,hqr] at hc hr
  by_contra! hbad
  have heqC : 2*P+Q = 2*(Fintype.card I:ℤ)-(S.card:ℤ) := by omega
  have heqR : P+2*Q = 2*(Fintype.card I:ℤ)-(S.card:ℤ) := by omega
  have hforce (j : I) (hj : j ∉ S) : q u j = 1 := by
    have hs : ∑ i, a i = ∑ i, (2*p i j+q i j) := by
      simp only [hsumA,sum_add_distrib,← mul_sum,hpc,hqc,heqC]
    have h := saturated_term a (fun i => 2*p i j+q i j) (hpointC j hj) hs u
    have h1 := hp u j
    have h2 := hq u j
    simp [a,hu] at h
    omega
  have hb (j : I) : 1-(if j ∈ S then (1:ℤ) else 0) ≤ q u j := by
    by_cases h : j ∈ S
    · simpa [h] using hq u j
    · simp [h,hforce j h]
  have hqsum := sum_le_sum (s := (univ : Finset I)) (fun j _ => hb j)
  simp only [sum_sub_distrib,hsum1,sum_const,card_univ,nsmul_eq_mul,hqr] at hqsum
  omega

end MyersonSupport

namespace MyersonSupport
theorem integer_transport {I J : Type*} [Fintype I] [Fintype J]
    (r : I → ℕ) (c : J → ℕ) (hs : ∑ i, r i = ∑ j, c j) :
    ∃ C : I → J → ℤ, (∀ i j, 0 ≤ C i j) ∧
      (∀ i, ∑ j, C i j = (r i : ℤ)) ∧
      (∀ j, ∑ i, C i j = (c j : ℤ)) := by
  classical
  have hcard : Fintype.card (Σ i : I, Fin (r i)) =
      Fintype.card (Σ j : J, Fin (c j)) := by
    simpa [Fintype.card_sigma] using hs
  let e : (Σ i : I, Fin (r i)) ≃ (Σ j : J, Fin (c j)) := Fintype.equivOfCardEq hcard
  let C (i : I) (j : J) : ℤ :=
    ∑ a : Fin (r i), if (e ⟨i,a⟩).1 = j then 1 else 0
  refine ⟨C,fun i j => ?_,fun i => ?_,fun j => ?_⟩
  · exact sum_nonneg fun a _ => by split <;> norm_num
  · unfold C
    rw [sum_comm]
    simp
  · unfold C
    rw [← Fintype.sum_sigma' (fun (i : I) (a : Fin (r i)) => if (e ⟨i,a⟩).1 = j then (1:ℤ) else 0)]
    rw [Equiv.sum_comp e (fun z : Σ j : J, Fin (c j) => if z.1 = j then (1:ℤ) else 0)]
    rw [Fintype.sum_sigma]
    calc
      (∑ k : J, ∑ _ : Fin (c k), if k = j then (1:ℤ) else 0) =
          ∑ k : J, if k = j then (c k : ℤ) else 0 := by
        apply sum_congr rfl
        intro k _
        by_cases h : k=j <;> simp [h]
      _ = (c j : ℤ) := by simp

public theorem padded_lift_decompose {I : Type*} [Fintype I] [DecidableEq I]
    (B : I → I → ℤ) (d : ℤ) (P Q : ℕ)
    (hd : (P:ℤ)-(Q:ℤ)=d)
    (hr : ∀ i, ∑ j, B i j = d) (hc : ∀ j, ∑ i, B i j = d)
    (hpr : ∀ i, ∑ j, max (B i j) 0 ≤ (P:ℤ))
    (hpc : ∀ j, ∑ i, max (B i j) 0 ≤ (P:ℤ)) :
    ∃ L R : List (Equiv.Perm I), L.length=P ∧ R.length=Q ∧
      ∀ i j, (L.map fun σ => entry σ i j).sum -
        (R.map fun σ => entry σ i j).sum = B i j := by
  classical
  let U (i j : I) := max (B i j) 0
  let V (i j : I) := max (-B i j) 0
  have hdiff (i j : I) : U i j - V i j = B i j := by
    dsimp [U,V]
    by_cases h : 0 ≤ B i j
    · rw [max_eq_left h,max_eq_right (by omega)]
      omega
    · rw [max_eq_right (by omega),max_eq_left (by omega)]
      omega
  let r (i : I) := ((P:ℤ)-∑ j, U i j).toNat
  let c (j : I) := ((P:ℤ)-∑ i, U i j).toNat
  have hrc (i : I) : (r i : ℤ) = (P:ℤ)-∑ j, U i j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hpr i))
  have hcc (j : I) : (c j : ℤ) = (P:ℤ)-∑ i, U i j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hpc j))
  have hs : ∑ i, r i = ∑ j, c j := by
    have he : (∑ i, (r i:ℤ)) = ∑ j, (c j:ℤ) := by
      simp only [hrc,hcc,sum_sub_distrib]
      rw [sum_comm (f := U)]
    exact_mod_cast he
  obtain ⟨C,hC,hCr,hCc⟩ := integer_transport r c hs
  let A (i j : I) := U i j+C i j
  let D (i j : I) := V i j+C i j
  have hAn (i j : I) : 0 ≤ A i j := add_nonneg (le_max_right _ _) (hC i j)
  have hDn (i j : I) : 0 ≤ D i j := add_nonneg (le_max_right _ _) (hC i j)
  have hAr (i : I) : ∑ j, A i j = (P:ℤ) := by
    simp [A,sum_add_distrib,hCr,hrc]
  have hAc (j : I) : ∑ i, A i j = (P:ℤ) := by
    simp [A,sum_add_distrib,hCc,hcc]
  have hDr (i : I) : ∑ j, D i j = (Q:ℤ) := by
    have he : ∑ j, (U i j-V i j) = d := by simp [hdiff,hr]
    rw [sum_sub_distrib] at he
    simp only [D,sum_add_distrib,hCr,hrc]
    omega
  have hDc (j : I) : ∑ i, D i j = (Q:ℤ) := by
    have he : ∑ i, (U i j-V i j) = d := by simp [hdiff,hc]
    rw [sum_sub_distrib] at he
    simp only [D,sum_add_distrib,hCc,hcc]
    omega
  obtain ⟨L,hL,hLe⟩ := regular_decompose P A hAn hAr hAc
  obtain ⟨R,hR,hRe⟩ := regular_decompose Q D hDn hDr hDc
  refine ⟨L,R,hL,hR,fun i j => ?_⟩
  rw [hLe,hRe]
  dsimp [A,D]
  linarith [hdiff i j]

end MyersonSupport

namespace MyersonSupport
variable {I : Type*} [Fintype I] [DecidableEq I]
@[expose] public def countEntry (L : List (Equiv.Perm I)) (i j : I) : ℤ :=
  (L.map fun σ => entry σ i j).sum

theorem count_nonneg (L : List (Equiv.Perm I)) (i j : I) :
    0 ≤ countEntry L i j := by
  induction L with
  | nil => simp [countEntry]
  | cons σ L ih =>
    simp only [countEntry,List.map_cons,List.sum_cons] at ih ⊢
    exact add_nonneg (entry_nonneg σ i j) ih

theorem count_row (L : List (Equiv.Perm I)) (i : I) :
    ∑ j, countEntry L i j = (L.length:ℤ) := by
  induction L with
  | nil => simp [countEntry]
  | cons σ L ih =>
    simp only [countEntry,List.map_cons,List.sum_cons,sum_add_distrib,entry_row,
      List.length_cons,Nat.cast_succ] at ih ⊢
    omega

theorem count_col (L : List (Equiv.Perm I)) (j : I) :
    ∑ i, countEntry L i j = (L.length:ℤ) := by
  induction L with
  | nil => simp [countEntry]
  | cons σ L ih =>
    simp only [countEntry,List.map_cons,List.sum_cons,sum_add_distrib,entry_col,
      List.length_cons,Nat.cast_succ] at ih ⊢
    omega

theorem signed_lift_iff (A : I → I → ℤ) (P Q : ℕ) :
    (∃ L R : List (Equiv.Perm I), L.length=P ∧ R.length=Q ∧
      ∀ i j, (countEntry L i j-countEntry R i j)%3 = A i j%3) ↔
    (∃ X Y : I → I → ℤ, (∀ i j, 0 ≤ X i j) ∧ (∀ i j, 0 ≤ Y i j) ∧
      (∀ i, ∑ j, X i j = (P:ℤ)) ∧ (∀ j, ∑ i, X i j = (P:ℤ)) ∧
      (∀ i, ∑ j, Y i j = (Q:ℤ)) ∧ (∀ j, ∑ i, Y i j = (Q:ℤ)) ∧
      ∀ i j, (X i j-Y i j)%3 = A i j%3) := by
  constructor
  · rintro ⟨L,R,hL,hR,h⟩
    refine ⟨countEntry L,countEntry R,count_nonneg L,count_nonneg R,?_,?_,?_,?_,h⟩
    · intro i; rw [count_row,hL]
    · intro j; rw [count_col,hL]
    · intro i; rw [count_row,hR]
    · intro j; rw [count_col,hR]
  · rintro ⟨X,Y,hX,hY,hXr,hXc,hYr,hYc,h⟩
    obtain ⟨L,hL,hLe⟩ := regular_decompose P X hX hXr hXc
    obtain ⟨R,hR,hRe⟩ := regular_decompose Q Y hY hYr hYc
    refine ⟨L,R,hL,hR,fun i j => ?_⟩
    simpa [countEntry,hLe,hRe] using h i j

theorem signed_block_lower (S : Finset I) (u v : I) (hu : u ∈ S) (hv : v ∉ S)
    (hsize : 2*(S.card:ℤ) < (Fintype.card I:ℤ))
    (L R : List (Equiv.Perm I))
    (hres : ∀ i j, (countEntry L i j-countEntry R i j)%3 =
      if (i ∈ S ↔ j ∈ S) then 1 else 2) :
    4*(Fintype.card I:ℤ)-2*(S.card:ℤ) < 3*((L.length:ℤ)+(R.length:ℤ)) := by
  exact block_lower S u v hu hv hsize (countEntry L) (countEntry R) L.length R.length
    (count_nonneg L) (count_nonneg R) (count_row L) (count_col L)
    (count_row R) (count_col R) hres

theorem five_lower (L R : List (Equiv.Perm (Fin 5)))
    (hres : ∀ i j, (countEntry L i j-countEntry R i j)%3 =
      if (i = (4:Fin 5) ↔ j = (4:Fin 5)) then 1 else 2) :
    7 ≤ L.length+R.length := by
  classical
  let S : Finset (Fin 5) := {4}
  have h := signed_block_lower S 4 0 (by simp [S]) (by simp [S])
    (by simp [S]) L R (by simpa [S] using hres)
  simp [S] at h
  omega

end MyersonSupport

namespace MyersonSupport
-- R006: actual matrix-level lower witnesses, not only line arithmetic.
@[expose] public def SemiMagic3 {I : Type*} [Fintype I] (A : I → I → ℤ) : Prop :=
  ∃ s : ℤ, (∀ i, (∑ j, A i j)%3=s) ∧ (∀ j, (∑ i, A i j)%3=s)

@[expose] public def Represents3 {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → I → ℤ) (L R : List (Equiv.Perm I)) : Prop :=
  ∀ i j, (countEntry L i j-countEntry R i j)%3 = A i j%3

def border {I : Type*} [DecidableEq I] (o : I) (diag : Bool) (i j : I) : ℤ :=
  if i=o ∨ j=o ∨ (diag=true ∧ i=j) then 1 else 2

theorem border_symm {I : Type*} [DecidableEq I] (o : I) (diag : Bool) (i j : I) :
    border o diag i j = border o diag j i := by
  by_cases hi : i=o <;> by_cases hj : j=o <;>
    simp [border,hi,hj,eq_comm]

theorem border_col_sum {I : Type*} [Fintype I] [DecidableEq I]
    (o j : I) (diag : Bool) :
    ∑ i, border o diag i j =
      if j=o then (Fintype.card I : ℤ) else
      2*(Fintype.card I : ℤ)-(if diag then 2 else 1) := by
  classical
  by_cases hj : j=o
  · simp [border,hj]
  · have he (i : I) : border o diag i j =
        2 - (if i=o then (1:ℤ) else 0) -
          (if diag=true ∧ i=j then (1:ℤ) else 0) := by
      by_cases hi : i=o
      · have hn : i≠j := by intro h; exact hj (h.symm.trans hi)
        simp [border,hi,hj,Ne.symm hj]
      · cases diag <;> by_cases h : i=j <;> simp [border,hi,hj,h]
    simp only [he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hj,if_false]
    cases diag <;> simp <;> omega

theorem border_row_sum {I : Type*} [Fintype I] [DecidableEq I]
    (o i : I) (diag : Bool) :
    ∑ j, border o diag i j =
      if i=o then (Fintype.card I : ℤ) else
      2*(Fintype.card I : ℤ)-(if diag then 2 else 1) := by
  rw [← border_col_sum o i diag]
  exact sum_congr rfl fun j _ => border_symm o diag i j

theorem border_semimagic {I : Type*} [Fintype I] [DecidableEq I]
    (o : I) (diag : Bool)
    (h : (Fintype.card I : ℤ)%3 = (if diag then 2 else 1)) :
    SemiMagic3 (border o diag) := by
  refine ⟨(Fintype.card I : ℤ)%3,?_,?_⟩
  · intro i; rw [border_row_sum]
    split
    · rfl
    · cases diag <;> simp at h ⊢ <;> omega
  · intro j; rw [border_col_sum]
    split
    · rfl
    · cases diag <;> simp at h ⊢ <;> omega

theorem border_lower {I : Type*} [Fintype I] [DecidableEq I]
    (o v : I) (hv : v≠o) (diag : Bool)
    (hn : (if diag then 2 else 1)+3 < (Fintype.card I : ℤ))
    (L R : List (Equiv.Perm I)) (hres : Represents3 (border o diag) L R) :
    4*(Fintype.card I : ℤ)-(if diag then 2 else 1) <
      3*((L.length : ℤ)+(R.length : ℤ)) := by
  classical
  let p := countEntry L
  let q := countEntry R
  let P : ℤ := L.length
  let Q : ℤ := R.length
  let N : ℤ := Fintype.card I
  let t : ℤ := if diag then 2 else 1
  change t+3<N at hn
  change 4*N-t<3*(P+Q)
  have hpointR (j : I) : 2 ≤ 2*p o j+q o j := by
    have h := hres o j
    change (p o j-q o j)%3 = (border o diag o j)%3 at h
    simp [border] at h
    have h1 := count_nonneg L o j
    have h2 := count_nonneg R o j
    change 0≤p o j at h1
    change 0≤q o j at h2
    omega
  have hpointC (i j : I) : border o diag i j ≤ p i j+2*q i j := by
    have h := hres i j
    change (p i j-q i j)%3 = (border o diag i j)%3 at h
    have h1 := count_nonneg L i j
    have h2 := count_nonneg R i j
    change 0≤p i j at h1
    change 0≤q i j at h2
    unfold border at h ⊢
    split at h <;> rename_i hh <;> simp [hh] at h ⊢ <;> omega
  have hpr (i : I) : ∑ j, p i j = P := count_row L i
  have hqr (i : I) : ∑ j, q i j = Q := count_row R i
  have hpc (j : I) : ∑ i, p i j = P := count_col L j
  have hqc (j : I) : ∑ i, q i j = Q := count_col R j
  have hcSum (j : I) (hj : j≠o) : ∑ i, border o diag i j = 2*N-t := by
    rw [border_col_sum]
    simp [hj,N,t]
  have hr := sum_le_sum (s := (univ : Finset I)) (fun j _ => hpointR j)
  have hc := sum_le_sum (s := (univ : Finset I)) (fun i _ => hpointC i v)
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,hpr,hqr] at hr
  change N*2≤2*P+Q at hr
  simp only [hcSum v hv,sum_add_distrib,← mul_sum,hpc,hqc] at hc
  by_contra! hbad
  have hEq : P+2*Q=2*N-t := by omega
  have hForce (j : I) (hj : j≠o) : p o j=1 := by
    have he : ∑ i, border o diag i j = ∑ i, (p i j+2*q i j) := by
      simp only [hcSum j hj,sum_add_distrib,← mul_sum,hpc,hqc,hEq]
    have hs := saturated_term (fun i => border o diag i j) (fun i => p i j+2*q i j)
      (fun i => hpointC i j) he o
    simp [border] at hs
    have hp := count_nonneg L o j
    have hq := count_nonneg R o j
    change 0≤p o j at hp
    change 0≤q o j at hq
    omega
  have hb (j : I) : 1-(if j=o then (1:ℤ) else 0) ≤ p o j := by
    by_cases hj : j=o
    · simpa [hj,p] using count_nonneg L o j
    · simp [hj,hForce j hj]
  have hsum := sum_le_sum (s := (univ : Finset I)) (fun j _ => hb j)
  simp [sum_sub_distrib,hpr] at hsum
  change N≤P+1 at hsum
  omega

theorem lower_mod1 (m : ℕ) (hm : 2≤m) :
    ∃ A : Fin (3*m+1) → Fin (3*m+1) → ℤ, SemiMagic3 A ∧
      ∀ L R : List (Equiv.Perm (Fin (3*m+1))), Represents3 A L R →
        4*m+2 ≤ L.length+R.length := by
  let o : Fin (3*m+1) := ⟨0,by omega⟩
  let v : Fin (3*m+1) := ⟨1,by omega⟩
  have hv : v≠o := by intro h; have := congrArg Fin.val h; simp [v,o] at this
  refine ⟨border o false, border_semimagic o false (by simp <;> omega), ?_⟩
  intro L R h
  have hb := border_lower o v hv false (by simp <;> omega) L R h
  simp at hb
  omega

theorem lower_mod2 (m : ℕ) (hm : 2≤m) :
    ∃ A : Fin (3*m+2) → Fin (3*m+2) → ℤ, SemiMagic3 A ∧
      ∀ L R : List (Equiv.Perm (Fin (3*m+2))), Represents3 A L R →
        4*m+3 ≤ L.length+R.length := by
  let o : Fin (3*m+2) := ⟨0,by omega⟩
  let v : Fin (3*m+2) := ⟨1,by omega⟩
  have hv : v≠o := by intro h; have := congrArg Fin.val h; simp [v,o] at this
  refine ⟨border o true, border_semimagic o true (by simp <;> omega), ?_⟩
  intro L R h
  have hb := border_lower o v hv true (by simp <;> omega) L R h
  simp at hb
  omega

theorem lower_mod0 (m : ℕ) (hm : 2≤m) :
    ∃ A : Fin (3*m) → Fin (3*m) → ℤ, SemiMagic3 A ∧
      ∀ L R : List (Equiv.Perm (Fin (3*m))), Represents3 A L R →
        4*m ≤ L.length+R.length := by
  classical
  let u : Fin (3*m) := ⟨0,by omega⟩
  let v : Fin (3*m) := ⟨1,by omega⟩
  have hv : v≠u := by intro h; have := congrArg Fin.val h; simp [v,u] at this
  let A : Fin (3*m) → Fin (3*m) → ℤ :=
    fun i _ => (if i=u then 1 else 0)+(if i=v then 2 else 0)
  refine ⟨A,⟨0,?_,?_⟩,?_⟩
  · intro i
    simp [A,sum_const,card_univ,nsmul_eq_mul]
    split <;> split <;> omega
  · intro j
    simp [A,sum_add_distrib]
  · intro L R h
    have hu (j : Fin (3*m)) : (countEntry L u j-countEntry R u j)%3=1 := by
      have he := h u j
      simpa [A,Ne.symm hv] using he
    have hv' (j : Fin (3*m)) : (countEntry L v j-countEntry R v j)%3=2 := by
      have he := h v j
      simpa [A,hv] using he
    have hb := constant_rows_lower L R u v hu hv'
    simp at hb
    omega

theorem lower_all (n : ℕ) (hn : 6≤n) :
    ∃ A : Fin n → Fin n → ℤ, SemiMagic3 A ∧
      ∀ L R : List (Equiv.Perm (Fin n)), Represents3 A L R →
        (4*n+2)/3 ≤ L.length+R.length := by
  have hq : 2≤n/3 := by omega
  have h : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases h with h|h|h
  · have he : n=3*(n/3) := by omega
    rw [he]
    obtain ⟨A,ha,hb⟩ := lower_mod0 (n/3) hq
    exact ⟨A,ha,fun L R hr => by have := hb L R hr; omega⟩
  · have he : n=3*(n/3)+1 := by omega
    rw [he]
    obtain ⟨A,ha,hb⟩ := lower_mod1 (n/3) hq
    exact ⟨A,ha,fun L R hr => by have := hb L R hr; omega⟩
  · have he : n=3*(n/3)+2 := by omega
    rw [he]
    obtain ⟨A,ha,hb⟩ := lower_mod2 (n/3) hq
    exact ⟨A,ha,fun L R hr => by have := hb L R hr; omega⟩

end MyersonSupport

namespace MyersonSupport
section Category
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
public abbrev CV (I J K : Type*) := I ⊕ ((I × K) ⊕ ((J × K) ⊕ J))
public abbrev CE (I J K : Type*) := (I × K) ⊕ ((I × J) ⊕ (J × K))
@[expose] public def cr (i : I) : CV I J K := .inl i
@[expose] public def crc (i : I) (k : K) : CV I J K := .inr (.inl (i,k))
@[expose] public def ccc (j : J) (k : K) : CV I J K := .inr (.inr (.inl (j,k)))
@[expose] public def cc (j : J) : CV I J K := .inr (.inr (.inr j))
@[expose] public def cs (c : I → J → K) : CE I J K → CV I J K
  | .inl (i,_) => cr i
  | .inr (.inl (i,j)) => crc i (c i j)
  | .inr (.inr (j,k)) => ccc j k
@[expose] public def cd (c : I → J → K) : CE I J K → CV I J K
  | .inl (i,k) => crc i k
  | .inr (.inl (i,j)) => ccc j (c i j)
  | .inr (.inr (j,_)) => cc j

-- For an arbitrary arc assignment, the four layer balances are exactly
-- the specified sums. This lemma is shared by rational and integer flow.
public theorem cat_balances {R : Type*} [AddCommGroup R]
    (c : I → J → K) (u : I → K → R) (x : I → J → R) (w : J → K → R) :
    let a : CE I J K → R := fun e => match e with
      | .inl (i,k) => u i k
      | .inr (.inl (i,j)) => x i j
      | .inr (.inr (j,k)) => w j k
    let bal := fun v : CV I J K =>
      (∑ e, if cs c e=v then a e else 0)-(∑ e, if cd c e=v then a e else 0)
    (∀ i, bal (cr i) = ∑ k, u i k) ∧
    (∀ i k, bal (crc i k) = (∑ j, if c i j=k then x i j else 0)-u i k) ∧
    (∀ j k, bal (ccc j k) = w j k-(∑ i, if c i j=k then x i j else 0)) ∧
    (∀ j, bal (cc j) = -(∑ k, w j k)) := by
  classical
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    simp [Fintype.sum_sum_type,Fintype.sum_prod_type,cs,cd,cr,crc,ccc,cc,
      ← Finset.sum_ite_irrel]
    rw [sum_comm]
    simp
  · intro i k
    simp [Fintype.sum_sum_type,Fintype.sum_prod_type,cs,cd,cr,crc,ccc,cc,
      Prod.mk.injEq,ite_and,← Finset.sum_ite_irrel]
    rw [sum_comm]
    simp
  · intro j k
    simp [Fintype.sum_sum_type,Fintype.sum_prod_type,cs,cd,cr,crc,ccc,cc,
      Prod.mk.injEq,ite_and,← Finset.sum_ite_irrel]
  · intro j
    simp [Fintype.sum_sum_type,Fintype.sum_prod_type,cs,cd,cr,crc,ccc,cc,
      ← Finset.sum_ite_irrel]
    rw [sum_comm]
    simp

public theorem sum_category {R : Type*} [AddCommMonoid R]
    (c : J → K) (x : J → R) :
    (∑ k : K, ∑ j : J, if c j=k then x j else 0) = ∑ j, x j := by
  classical
  rw [sum_comm]
  simp

public theorem category_round (c : I → J → K) (f : I → J → ℚ)
    (r : I → ℤ) (s : J → ℤ) (l : I → K → ℤ) (h : J → K → ℤ)
    (hf : ∀ i j, 0≤f i j ∧ f i j≤1)
    (hr : ∀ i, ∑ j, f i j = (r i:ℚ))
    (hc : ∀ j, ∑ i, f i j = (s j:ℚ))
    (hl : ∀ i k, (l i k:ℚ) ≤ (∑ j, if c i j=k then f i j else 0) ∧
      (∑ j, if c i j=k then f i j else 0) ≤ (l i k:ℚ)+1)
    (hh : ∀ j k, (h j k:ℚ) ≤ (∑ i, if c i j=k then f i j else 0) ∧
      (∑ i, if c i j=k then f i j else 0) ≤ (h j k:ℚ)+1) :
    ∃ X : I → J → ℤ,
      (∀ i j, X i j=0 ∨ X i j=1) ∧
      (∀ i j, f i j=0 → X i j=0) ∧
      (∀ i j, f i j=1 → X i j=1) ∧
      (∀ i, ∑ j, X i j=r i) ∧
      (∀ j, ∑ i, X i j=s j) ∧
      (∀ i k, let t := ∑ j, if c i j=k then X i j else 0
        (t=l i k ∨ t=l i k+1) ∧
        ((∑ j, if c i j=k then f i j else 0)=(l i k:ℚ) → t=l i k) ∧
        ((∑ j, if c i j=k then f i j else 0)=(l i k:ℚ)+1 → t=l i k+1)) ∧
      (∀ j k, let t := ∑ i, if c i j=k then X i j else 0
        (t=h j k ∨ t=h j k+1) ∧
        ((∑ i, if c i j=k then f i j else 0)=(h j k:ℚ) → t=h j k) ∧
        ((∑ i, if c i j=k then f i j else 0)=(h j k:ℚ)+1 → t=h j k+1)) := by
  classical
  let u (i : I) (k : K) := ∑ j, if c i j=k then f i j else 0
  let w (j : J) (k : K) := ∑ i, if c i j=k then f i j else 0
  let a : CE I J K → ℚ := fun e => match e with
    | .inl (i,k) => u i k
    | .inr (.inl (i,j)) => f i j
    | .inr (.inr (j,k)) => w j k
  let lo : CE I J K → ℤ := fun e => match e with
    | .inl (i,k) => l i k
    | .inr (.inl _) => 0
    | .inr (.inr (j,k)) => h j k
  let b : CV I J K → ℤ := fun v => match v with
    | .inl i => r i
    | .inr (.inl _) => 0
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr j)) => -s j
  have hne : ∀ e, cs c e ≠ cd c e := by
    intro e
    rcases e with ⟨i,k⟩|⟨⟨i,j⟩|⟨j,k⟩⟩ <;> simp [cs,cd,cr,crc,ccc,cc]
  have ha : ∀ e, (lo e:ℚ)≤a e ∧ a e≤(lo e:ℚ)+1 := by
    intro e
    rcases e with ⟨i,k⟩|⟨⟨i,j⟩|⟨j,k⟩⟩
    · exact hl i k
    · simpa [lo,a] using hf i j
    · exact hh j k
  have hb : ∀ v, (∑ e, if cs c e=v then a e else 0)-
      (∑ e, if cd c e=v then a e else 0)=(b v:ℚ) := by
    obtain ⟨h1,h2,h3,h4⟩ := cat_balances c u f w
    intro v
    rcases v with i|⟨⟨i,k⟩|⟨⟨j,k⟩|j⟩⟩
    · change _ = (r i:ℚ)
      exact (h1 i).trans ((sum_category (c i) (f i)).trans (hr i))
    · change _ = (0:ℚ)
      exact (h2 i k).trans (sub_self _)
    · change _ = (0:ℚ)
      exact (h3 j k).trans (sub_self _)
    · change _ = ((-s j : ℤ):ℚ)
      exact (h4 j).trans (by rw [show (∑ k,w j k)=∑ i,f i j from sum_category (fun i=>c i j) (fun i=>f i j),hc,Int.cast_neg])
  obtain ⟨z,hz,hz0,hz1,hzb⟩ := integer_flow_round (cs c) (cd c) a lo b hne ha hb
  let U (i : I) (k : K) := z (.inl (i,k))
  let X (i : I) (j : J) := z (.inr (.inl (i,j)))
  let W (j : J) (k : K) := z (.inr (.inr (j,k)))
  have hzfun : z = (fun e => match e with
    | .inl (i,k) => U i k
    | .inr (.inl (i,j)) => X i j
    | .inr (.inr (j,k)) => W j k) := by
    funext e
    rcases e with ⟨i,k⟩|⟨⟨i,j⟩|⟨j,k⟩⟩ <;> rfl
  have hbal := hzb
  rw [hzfun] at hbal
  obtain ⟨h1,h2,h3,h4⟩ := cat_balances c U X W
  have hur (i : I) : ∑ k,U i k = r i := (h1 i).symm.trans (hbal (cr i))
  have hwc (j : J) : ∑ k,W j k = s j := by
    have he := (h4 j).symm.trans (hbal (cc j))
    change -(∑ k,W j k) = -s j at he
    omega
  have hu (i : I) (k : K) : (∑ j, if c i j=k then X i j else 0)=U i k := by
    have he := (h2 i k).symm.trans (hbal (crc i k))
    change _ - U i k=0 at he
    omega
  have hw (j : J) (k : K) : (∑ i, if c i j=k then X i j else 0)=W j k := by
    have he := (h3 j k).symm.trans (hbal (ccc j k))
    change W j k - _=0 at he
    omega
  refine ⟨X,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    simpa [X,lo] using hz (.inr (.inl (i,j)))
  · intro i j he
    exact hz0 (.inr (.inl (i,j))) (by simpa [a,lo] using he)
  · intro i j he
    exact hz1 (.inr (.inl (i,j))) (by simpa [a,lo] using he)
  · intro i
    rw [← sum_category (c i) (X i)]
    simp only [hu,hur]
  · intro j
    rw [← sum_category (fun i=>c i j) (fun i=>X i j)]
    simp only [hw,hwc]
  · intro i k
    dsimp
    rw [hu]
    exact ⟨hz (.inl (i,k)), hz0 (.inl (i,k)), hz1 (.inl (i,k))⟩
  · intro j k
    dsimp
    rw [hw]
    exact ⟨hz (.inr (.inr (j,k))), hz0 (.inr (.inr (j,k))), hz1 (.inr (.inr (j,k)))⟩

end Category
end MyersonSupport

namespace MyersonSupport
-- Negative control: the integral-margin hypothesis cannot be removed,
-- even on a one-cell matrix of value 1/2.
theorem nonintegral_margin_obstruction :
    ¬ ∃ X : Fin 1 → Fin 1 → ℤ, (∑ j, (X 0 j : ℚ)) = 1/2 := by
  rintro ⟨X,h⟩
  simp at h
  have hq : (2:ℚ)*(X 0 0:ℚ)=1 := by linarith
  have hi : (2:ℤ)*X 0 0=1 := by exact_mod_cast hq
  omega

-- U2a: derive exact integral row/column quotas from the original congruence.
-- For any category lower representatives L and constant fractional center d/n,
-- no independent existence assumption on integral quotas is needed.
theorem lift_category {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K]
    (A : I → I → ℤ) (c : I → I → K) (L : K → ℤ) (d : ℤ)
    (f : I → I → ℚ) (l h : I → K → ℤ)
    (hn : 0 < Fintype.card I)
    (hres : ∀ i j, (L (c i j))%3 = (A i j)%3)
    (hr : ∀ i, (∑ j, L (c i j))%3=d%3)
    (hc : ∀ j, (∑ i, L (c i j))%3=d%3)
    (hf : ∀ i j, 0≤f i j ∧ f i j≤1)
    (hcenter : ∀ i j, (L (c i j):ℚ)+3*f i j=(d:ℚ)/(Fintype.card I:ℚ))
    (hl : ∀ i k, (l i k:ℚ) ≤ (∑ j, if c i j=k then f i j else 0) ∧
      (∑ j, if c i j=k then f i j else 0) ≤ (l i k:ℚ)+1)
    (hh : ∀ j k, (h j k:ℚ) ≤ (∑ i, if c i j=k then f i j else 0) ∧
      (∑ i, if c i j=k then f i j else 0) ≤ (h j k:ℚ)+1) :
    ∃ X B : I → I → ℤ,
      (∀ i j, X i j=0 ∨ X i j=1) ∧
      (∀ i j, f i j=0 → X i j=0) ∧
      (∀ i j, f i j=1 → X i j=1) ∧
      (∀ i j, B i j=L (c i j)+3*X i j) ∧
      (∀ i j, B i j%3=A i j%3) ∧
      (∀ i, ∑ j,B i j=d) ∧ (∀ j, ∑ i,B i j=d) ∧
      (∀ i k, let t := ∑ j, if c i j=k then X i j else 0
        (t=l i k ∨ t=l i k+1) ∧
        ((∑ j, if c i j=k then f i j else 0)=(l i k:ℚ) → t=l i k) ∧
        ((∑ j, if c i j=k then f i j else 0)=(l i k:ℚ)+1 → t=l i k+1)) ∧
      (∀ j k, let t := ∑ i, if c i j=k then X i j else 0
        (t=h j k ∨ t=h j k+1) ∧
        ((∑ i, if c i j=k then f i j else 0)=(h j k:ℚ) → t=h j k) ∧
        ((∑ i, if c i j=k then f i j else 0)=(h j k:ℚ)+1 → t=h j k+1)) := by
  classical
  let r (i : I) : ℤ := (d-∑ j,L (c i j))/3
  let s (j : I) : ℤ := (d-∑ i,L (c i j))/3
  have hrd (i : I) : (∑ j,L (c i j))+3*r i=d := by
    have he := hr i
    dsimp [r]
    omega
  have hcd (j : I) : (∑ i,L (c i j))+3*s j=d := by
    have he := hc j
    dsimp [s]
    omega
  have hnq : (Fintype.card I:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have hconst : (∑ _ : I, (d:ℚ)/(Fintype.card I:ℚ))=(d:ℚ) := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm,div_mul_cancel₀ _ hnq]
  have hrow (i : I) : ∑ j,f i j=(r i:ℚ) := by
    have he : (∑ j, ((L (c i j):ℚ)+3*f i j))=(d:ℚ) := by
      simp only [hcenter,hconst]
    simp only [sum_add_distrib,← mul_sum] at he
    have he' : ((∑ j,L (c i j):ℤ):ℚ)+3*(r i:ℚ)=(d:ℚ) := by
      exact_mod_cast hrd i
    push_cast at he'
    linarith
  have hcol (j : I) : ∑ i,f i j=(s j:ℚ) := by
    have he : (∑ i, ((L (c i j):ℚ)+3*f i j))=(d:ℚ) := by
      simp only [hcenter,hconst]
    simp only [sum_add_distrib,← mul_sum] at he
    have he' : ((∑ i,L (c i j):ℤ):ℚ)+3*(s j:ℚ)=(d:ℚ) := by
      exact_mod_cast hcd j
    push_cast at he'
    linarith
  obtain ⟨X,hX,hX0,hX1,hXr,hXc,hXl,hXh⟩ := category_round c f r s l h hf hrow hcol hl hh
  let B (i j : I) := L (c i j)+3*X i j
  refine ⟨X,B,hX,hX0,hX1,fun _ _=>rfl,?_,?_,?_,hXl,hXh⟩
  · intro i j
    have he := hres i j
    dsimp [B]
    omega
  · intro i
    simp only [B,sum_add_distrib,← mul_sum,hXr,hrd]
  · intro j
    simp only [B,sum_add_distrib,← mul_sum,hXc,hcd]
end MyersonSupport

namespace MyersonSupport
section Profiles
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

theorem weighted_category_sum {R : Type*} [Semiring R]
    (c : I → K) (a : K → R) (x : I → R) :
    (∑ i, a (c i)*x i) = ∑ k, a k*(∑ i, if c i=k then x i else 0) := by
  classical
  calc
    _ = ∑ i, ∑ k, if c i=k then a k*x i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [show (∑ k, if c i=k then a k*x i else 0) = ∑ k, if k=c i then a k*x i else 0 from
        sum_congr rfl (fun k _ => by
          by_cases h : c i=k
          · simp [h]
          · simp [h,Ne.symm h])]
      simp
    _ = ∑ k, ∑ i, if c i=k then a k*x i else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      by_cases h : c i=k <;> simp [h]

@[expose] public def lineCount (c : I → K) (k : K) : ℤ := ∑ i, if c i=k then 1 else 0
@[expose] public def upperCount (c : I → K) (X : I → ℤ) (k : K) : ℤ := ∑ i, if c i=k then X i else 0

public theorem line_count_total (c : I → K) :
    ∑ k, lineCount c k = (Fintype.card I:ℤ) := by
  classical
  unfold lineCount
  rw [sum_category]
  simp

public theorem line_count_bounds (c : I → K) (X : I → ℤ)
    (hx : ∀ i, X i=0 ∨ X i=1) (k : K) :
    0 ≤ upperCount c X k ∧ upperCount c X k ≤ lineCount c k := by
  constructor
  · apply sum_nonneg
    intro i _
    by_cases hc : c i=k <;> rcases hx i with h|h <;> simp [hc,h]
  · apply sum_le_sum
    intro i _
    by_cases hc : c i=k <;> rcases hx i with h|h <;> simp [hc,h]

theorem profile_fraction (c : I → K) (g : K → ℚ) (k : K) :
    (∑ i, if c i=k then g (c i) else 0) = (lineCount c k:ℚ)*g k := by
  unfold lineCount
  push_cast
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : c i=k <;> simp [h]

public theorem profile_sum (c : I → K) (L : K → ℤ) (X : I → ℤ) :
    (∑ i, (L (c i)+3*X i)) =
       ∑ k, (L k*lineCount c k+3*upperCount c X k) := by
  classical
  have h := weighted_category_sum c L (fun _ => (1:ℤ))
  simp only [mul_one] at h
  simp only [sum_add_distrib,← mul_sum,upperCount,lineCount] at *
  rw [h, sum_category]

public theorem profile_positive (c : I → K) (L : K → ℤ) (X : I → ℤ)
    (hx : ∀ i, X i=0 ∨ X i=1) :
    (∑ i, max (L (c i)+3*X i) 0) =
      ∑ k, (max (L k) 0*lineCount c k+
         (max (L k+3) 0-max (L k) 0)*upperCount c X k) := by
  classical
  have he (i : I) : max (L (c i)+3*X i) 0 =
      max (L (c i)) 0+(max (L (c i)+3) 0-max (L (c i)) 0)*X i := by
    rcases hx i with h|h
    · simp [h]
    · simp [h]
  simp only [he,sum_add_distrib]
  have h := weighted_category_sum c (fun k => max (L k) 0) (fun _ => (1:ℤ))
  simp only [mul_one] at h
  rw [h,weighted_category_sum c (fun k=>max (L k+3) 0-max (L k) 0) X]
  rfl

end Profiles
end MyersonSupport

namespace MyersonSupport
-- U2c: exact rational rounding brackets without any extra floor dependency.
public theorem quotient_bracket (a b : ℤ) (hb : 0<b) :
    ((a/b:ℤ):ℚ) ≤ (a:ℚ)/(b:ℚ) ∧
      (a:ℚ)/(b:ℚ) < ((a/b:ℤ):ℚ)+1 := by
  have hbq : (0:ℚ)<(b:ℚ) := by exact_mod_cast hb
  have he := Int.ediv_mul_add_emod a b
  have h0 := Int.emod_nonneg a (ne_of_gt hb)
  have h1 := Int.emod_lt_of_pos a hb
  constructor
  · apply (le_div_iff₀ hbq).2
    exact_mod_cast (show a/b*b≤a by omega)
  · apply (div_lt_iff₀ hbq).2
    have heq : ((a/b:ℤ):ℚ)*(b:ℚ)+((a%b:ℤ):ℚ)=(a:ℚ) := by exact_mod_cast he
    have hlt : ((a%b:ℤ):ℚ)<(b:ℚ) := by exact_mod_cast h1
    nlinarith

public theorem sum_mod_three {I : Type*} [Fintype I] (a b : I → ℤ)
    (h : ∀ i, a i%3=b i%3) :
    (∑ i,a i)%3=(∑ i,b i)%3 := by
  classical
  have go (S : Finset I) : (∑ i∈S,a i)%3=(∑ i∈S,b i)%3 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi,sum_insert hi]
      calc
        _ = (a i%3+(∑ j∈S,a j)%3)%3 := Int.add_emod _ _ _
        _ = (b i%3+(∑ j∈S,b j)%3)%3 := by rw [h i,ih]
        _ = _ := (Int.add_emod _ _ _).symm
  exact go univ

public theorem bracket_error (t q : ℤ) (v : ℚ)
    (hv : (q:ℚ)≤v ∧ v<(q:ℚ)+1)
    (ht : t=q ∨ t=q+1)
    (he : v=(q:ℚ) → t=q) :
    v-1<(t:ℚ) ∧ (t:ℚ)<v+1 := by
  rcases ht with h|h
  · rw [h]
    constructor <;> linarith [hv.1,hv.2]
  · have hh : v≠(q:ℚ) := by
      intro hv'
      have := he hv'
      omega
    have hlt := lt_of_le_of_ne hv.1 (Ne.symm hh)
    rw [h,Int.cast_add,Int.cast_one]
    constructor <;> linarith [hlt,hv.2]

-- All margin brackets are now constructed, not assumed.
-- g is the fractional upper choice at a given category.
theorem constant_category_lift {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq I] [DecidableEq K]
    (A : I → I → ℤ) (c : I → I → K) (L : K → ℤ) (d : ℤ)
    (hn : 0<Fintype.card I)
    (hres : ∀ i j, (L (c i j))%3=(A i j)%3)
    (hr : ∀ i, (∑ j,A i j)%3=d%3)
    (hc : ∀ j, (∑ i,A i j)%3=d%3)
    (hf : ∀ k, 0≤d-(Fintype.card I:ℤ)*L k ∧
      d-(Fintype.card I:ℤ)*L k≤3*(Fintype.card I:ℤ)) :
    let g (k : K) : ℚ := (d-(Fintype.card I:ℤ)*L k:ℤ)/(3*(Fintype.card I:ℚ))
    ∃ X B : I → I → ℤ,
      (∀ i j, X i j=0 ∨ X i j=1) ∧
      (∀ i j, g (c i j)=0 → X i j=0) ∧
      (∀ i j, g (c i j)=1 → X i j=1) ∧
      (∀ i j, B i j=L (c i j)+3*X i j) ∧
      (∀ i j, B i j%3=A i j%3) ∧
      (∀ i, ∑ j,B i j=d) ∧ (∀ j, ∑ i,B i j=d) ∧
      (∀ i k, let v : ℚ := (lineCount (c i) k:ℚ)*g k
        v-1<(upperCount (c i) (X i) k:ℚ) ∧
        (upperCount (c i) (X i) k:ℚ)<v+1) ∧
      (∀ j k, let v : ℚ := (lineCount (fun i=>c i j) k:ℚ)*g k
        v-1<(upperCount (fun i=>c i j) (fun i=>X i j) k:ℚ) ∧
        (upperCount (fun i=>c i j) (fun i=>X i j) k:ℚ)<v+1) := by
  classical
  dsimp
  let N : ℤ := Fintype.card I
  let D : ℤ := 3*N
  let G (k : K) : ℤ := d-N*L k
  let g (k : K) : ℚ := (G k:ℚ)/(D:ℚ)
  have hN : 0<N := by
    change 0 < (Fintype.card I:ℤ)
    exact_mod_cast hn
  have hD : 0<D := by dsimp [D]; omega
  have hDq : (0:ℚ)<(D:ℚ) := by exact_mod_cast hD
  have hNq : (N:ℚ)≠0 := by exact_mod_cast ne_of_gt hN
  have hg (k : K) : 0≤g k ∧ g k≤1 := by
    have h := hf k
    change 0≤G k ∧ G k≤D at h
    constructor
    · exact div_nonneg (by exact_mod_cast h.1) (le_of_lt hDq)
    · apply (div_le_iff₀ hDq).2
      simpa using (show (G k:ℚ)≤(D:ℚ) by exact_mod_cast h.2)
  have hcenter (k : K) : (L k:ℚ)+3*g k=(d:ℚ)/(Fintype.card I:ℚ) := by
    have he : (Fintype.card I:ℚ)=(N:ℚ) := by simp [N]
    rw [he]
    have hG : (G k:ℚ)=(d:ℚ)-(N:ℚ)*(L k:ℚ) := by simp [G]
    have hDD : (D:ℚ)=3*(N:ℚ) := by simp [D]
    dsimp [g]
    rw [hG,hDD]
    apply (eq_div_iff hNq).2
    rw [add_mul]
    have hterm : 3 * ((↑d - ↑N * ↑(L k)) / (3 * ↑N)) * (N:ℚ) =
        (d:ℚ)-(N:ℚ)*(L k:ℚ) := by
      calc
        _ = ((↑d - ↑N * ↑(L k)) / (3 * ↑N)) * (3 * (N:ℚ)) := by ac_rfl
        _ = _ := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hNq)
    rw [hterm,mul_comm (L k:ℚ) (N:ℚ)]
    linarith
  let f (i j : I) := g (c i j)
  let l (i : I) (k : K) : ℤ := lineCount (c i) k*G k/D
  let h (j : I) (k : K) : ℤ := lineCount (fun i=>c i j) k*G k/D
  have hrv (i : I) (k : K) :
      (∑ j, if c i j=k then f i j else 0) =
        (lineCount (c i) k*G k:ℤ)/(D:ℚ) := by
    rw [show _ = (lineCount (c i) k:ℚ)*g k from profile_fraction (c i) g k]
    simp [g,mul_div_assoc]
  have hcv (j : I) (k : K) :
      (∑ i, if c i j=k then f i j else 0) =
        (lineCount (fun i=>c i j) k*G k:ℤ)/(D:ℚ) := by
    rw [show _ = (lineCount (fun i=>c i j) k:ℚ)*g k from profile_fraction (fun i=>c i j) g k]
    simp [g,mul_div_assoc]
  have hrl (i : I) (k : K) :
      (l i k:ℚ)≤(∑ j, if c i j=k then f i j else 0) ∧
      (∑ j, if c i j=k then f i j else 0)<(l i k:ℚ)+1 := by
    rw [hrv]
    exact quotient_bracket _ _ hD
  have hcl (j : I) (k : K) :
      (h j k:ℚ)≤(∑ i, if c i j=k then f i j else 0) ∧
      (∑ i, if c i j=k then f i j else 0)<(h j k:ℚ)+1 := by
    rw [hcv]
    exact quotient_bracket _ _ hD
  obtain ⟨X,B,hX,hX0,hX1,hB,hBA,hBr,hBc,hXl,hXh⟩ :=
    lift_category A c L d f l h hn hres
      (fun i => (sum_mod_three _ _ (hres i)).trans (hr i))
      (fun j => (sum_mod_three _ _ (fun i=>hres i j)).trans (hc j))
      (fun i j => hg (c i j)) (fun i j => hcenter (c i j))
      (fun i k => ⟨(hrl i k).1,(hrl i k).2.le⟩)
      (fun j k => ⟨(hcl j k).1,(hcl j k).2.le⟩)
  have hg_eq (k : K) : g k = (d-(Fintype.card I:ℤ)*L k:ℤ)/(3*(Fintype.card I:ℚ)) := by
    simp [g,G,D,N]
  refine ⟨X,B,hX,?_,?_,hB,hBA,hBr,hBc,?_,?_⟩
  · intro i j he
    apply hX0
    rw [show f i j=g (c i j) from rfl,hg_eq]
    exact he
  · intro i j he
    apply hX1
    rw [show f i j=g (c i j) from rfl,hg_eq]
    exact he
  · intro i k
    have hx := hXl i k
    dsimp at hx
    have he := bracket_error _ _ _ (hrl i k) hx.1 hx.2.1
    rw [show (∑ j, if c i j=k then f i j else 0) = (lineCount (c i) k:ℚ)*g k from profile_fraction (c i) g k,hg_eq] at he
    exact he
  · intro j k
    have hx := hXh j k
    dsimp at hx
    have he := bracket_error _ _ _ (hcl j k) hx.1 hx.2.1
    rw [show (∑ i, if c i j=k then f i j else 0) = (lineCount (fun i=>c i j) k:ℚ)*g k from profile_fraction (fun i=>c i j) g k,hg_eq] at he
    exact he
end MyersonSupport

namespace MyersonSupport
public theorem fin3_sum {R : Type*} [AddCommMonoid R] (f : Fin 3 → R) :
    (∑ k,f k)=f 0+f 1+f 2 := by
  classical
  have hu : (univ : Finset (Fin 3)) = {0,1,2} := by
    ext i
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by have := i.isLt; omega
    rcases h with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rw [hu]
  norm_num [sum_insert,add_assoc]

@[expose] public def low01 (k : Fin 3) : ℤ := if k=0 then 0 else if k=1 then -2 else -1
@[expose] public def lowNeg (k : Fin 3) : ℤ := if k=0 then -3 else if k=1 then -2 else -1
@[expose] public def lowFour (k : Fin 3) : ℤ := if k=0 then 0 else if k=1 then 1 else -1

public theorem profiles01 {I : Type*} [Fintype I] (c : I → Fin 3) (X : I → ℤ)
    (hx : ∀ i, X i=0 ∨ X i=1) :
    let k := lineCount c
    let x := upperCount c X
    (∑ i,(low01 (c i)+3*X i)) = 3*(x 0+x 1+x 2)-2*k 1-k 2 ∧
    (∑ i,max (low01 (c i)+3*X i) 0) = 3*x 0+x 1+2*x 2 := by
  dsimp
  have hs := profile_sum c low01 X
  have hp := profile_positive c low01 X hx
  norm_num [fin3_sum,low01] at hs hp
  constructor <;> simp only [low01] <;> omega

public theorem profilesNeg {I : Type*} [Fintype I] (c : I → Fin 3) (X : I → ℤ)
    (hx : ∀ i, X i=0 ∨ X i=1) :
    let k := lineCount c
    let x := upperCount c X
    (∑ i,(lowNeg (c i)+3*X i)) = 3*(x 0+x 1+x 2)-3*k 0-2*k 1-k 2 ∧
    (∑ i,max (lowNeg (c i)+3*X i) 0) = x 1+2*x 2 := by
  dsimp
  have hs := profile_sum c lowNeg X
  have hp := profile_positive c lowNeg X hx
  norm_num [fin3_sum,lowNeg] at hs hp
  constructor <;> simp only [lowNeg] <;> omega

public theorem profilesFour {I : Type*} [Fintype I] (c : I → Fin 3) (X : I → ℤ)
    (hx : ∀ i, X i=0 ∨ X i=1) :
    let k := lineCount c
    let x := upperCount c X
    (∑ i,(lowFour (c i)+3*X i)) = 3*(x 0+x 1+x 2)+k 1-k 2 ∧
    (∑ i,max (lowFour (c i)+3*X i) 0) = 3*x 0+k 1+3*x 1+2*x 2 := by
  dsimp
  have hs := profile_sum c lowFour X
  have hp := profile_positive c lowFour X hx
  norm_num [fin3_sum,lowFour] at hs hp
  constructor <;> simp only [lowFour] <;> omega

public theorem ratio_eq (n d a : ℤ) (hn : 0<n) :
    (d-n*a:ℤ)/(3*(n:ℚ))=((d:ℚ)/(n:ℚ)-(a:ℚ))/3 := by
  have hnq : (n:ℚ)≠0 := by exact_mod_cast ne_of_gt hn
  have h3 : (3:ℚ)≠0 := by norm_num
  apply (eq_div_iff h3).2
  apply mul_right_cancel₀ hnq
  calc
    _ = ((d-n*a:ℤ)/(3*(n:ℚ)))*(3*(n:ℚ)) := by ac_rfl
    _ = (d-n*a:ℤ) := div_mul_cancel₀ _ (mul_ne_zero h3 hnq)
    _ = ((d:ℚ)/(n:ℚ)-(a:ℚ))*(n:ℚ) := by
      rw [sub_mul,div_mul_cancel₀ _ hnq,mul_comm (a:ℚ) (n:ℚ)]
      push_cast
      rfl

-- In these lemmas all rounding inequalities are strict <1 errors, exactly
-- as supplied by constant_category_lift, not additional guessed quotas.
public theorem zero_profile_bound (n k0 k1 k2 x0 x1 x2 p : ℤ)
    (hk0 : 0≤k0) (hk1 : 0≤k1) (hk2 : 0≤k2)
    (hs : k0+k1+k2=n)
    (hx0 : 0≤x0)
    (h0 : (x0:ℚ)<1)
    (h2 : (x2:ℚ)<(k2:ℚ)/3+1)
    (hline : 3*(x0+x1+x2)-2*k1-k2=0)
    (hp : p=3*x0+x1+2*x2) :
    p≤(2*n+2)/3 := by
  have hzq : (x0:ℚ)<(1:ℚ) := h0
  have hz : x0<1 := by exact_mod_cast hzq
  have hq : (3:ℚ)*(x2:ℚ)<(k2:ℚ)+3 := by linarith
  have hi : 3*x2<k2+3 := by exact_mod_cast hq
  omega

public theorem one_profile_bound (n k0 k1 k2 x0 x1 x2 p : ℤ) (t : ℚ)
    (hk0 : 0≤k0) (hk1 : 0≤k1) (hk2 : 0≤k2)
    (hs : k0+k1+k2=n)
    (hx0 : 0≤x0) (hx0k : x0≤k0)
    (ht : 0≤t) (htn : (n:ℚ)*t=1)
    (h0 : (x0:ℚ)<(k0:ℚ)*(t/3)+1)
    (h1 : (k1:ℚ)*((t+2)/3)-1<(x1:ℚ))
    (h2 : (x2:ℚ)<(k2:ℚ)*((t+1)/3)+1)
    (hline : 3*(x0+x1+x2)-2*k1-k2=1)
    (hp : p=3*x0+x1+2*x2) :
    p≤(2*n-1)/3+2 := by
  have hk0n : (k0:ℚ)≤(n:ℚ) := by exact_mod_cast (show k0≤n by omega)
  have hk2n : (k2:ℚ)≤(n:ℚ) := by exact_mod_cast (show k2≤n by omega)
  have h0t : (k0:ℚ)*t≤1 := by
    calc _ ≤ (n:ℚ)*t := mul_le_mul_of_nonneg_right hk0n ht
         _ = _ := htn
  have h2t : (k2:ℚ)*t≤1 := by
    calc _ ≤ (n:ℚ)*t := mul_le_mul_of_nonneg_right hk2n ht
         _ = _ := htn
  have h1t : 0≤(k1:ℚ)*t := mul_nonneg (by exact_mod_cast hk1) ht
  have h0q : (x0:ℚ)<2 := by nlinarith
  have h1q : 2*(k1:ℚ)-3<3*(x1:ℚ) := by nlinarith
  have h2q : 3*(x2:ℚ)<(k2:ℚ)+4 := by nlinarith
  have h0i : x0<2 := by exact_mod_cast h0q
  have h1i : 2*k1-3<3*x1 := by exact_mod_cast h1q
  have h2i : 3*x2<k2+4 := by exact_mod_cast h2q
  omega

public theorem neg_profile_bound (n k0 k1 k2 x0 x1 x2 p : ℤ) (t : ℚ)
    (hk0 : 0≤k0) (hk1 : 0≤k1) (hk2 : 0≤k2)
    (hs : k0+k1+k2=n)
    (hx0 : 0≤x0) (hx0k : x0≤k0)
    (ht : t≤0) (htn : (n:ℚ)*t= -2)
    (h0 : (k0:ℚ)*((t+3)/3)-1<(x0:ℚ))
    (h2 : (x2:ℚ)<(k2:ℚ)*((t+1)/3)+1)
    (hline : 3*(x0+x1+x2)-3*k0-2*k1-k2= -2)
    (hp : p=x1+2*x2) :
    p≤(2*n+1)/3 := by
  have hk0n : (k0:ℚ)≤(n:ℚ) := by exact_mod_cast (show k0≤n by omega)
  have h0t : -2≤(k0:ℚ)*t := by
    calc _ = (n:ℚ)*t := htn.symm
         _ ≤ _ := mul_le_mul_of_nonpos_right hk0n ht
  have h2t : (k2:ℚ)*t≤0 := mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hk2) ht
  have h0q : (k0:ℚ)-(x0:ℚ)<2 := by nlinarith
  have h2q : 3*(x2:ℚ)<(k2:ℚ)+3 := by nlinarith
  have h0i : k0-x0<2 := by exact_mod_cast h0q
  have h2i : 3*x2<k2+3 := by exact_mod_cast h2q
  omega

public theorem four_profile_bound (k0 k1 k2 x0 x1 x2 p : ℤ)
    (hk0 : 0≤k0) (hk1 : 0≤k1) (hk2 : 0≤k2)
    (hs : k0+k1+k2=4)
    (hx0 : 0≤x0) (hx0k : x0≤k0)
    (hx1 : 0≤x1) (h1 : (x1:ℚ)<1)
    (h2 : 2*(k2:ℚ)/3-1<(x2:ℚ))
    (hline : 3*(x0+x1+x2)+k1-k2=4)
    (hp : p=3*x0+k1+3*x1+2*x2) :
    p≤5 := by
  have h1i : x1<1 := by exact_mod_cast h1
  have h2q : 2*(k2:ℚ)-3<3*(x2:ℚ) := by linarith
  have h2i : 2*k2-3<3*x2 := by exact_mod_cast h2q
  omega

end MyersonSupport

namespace MyersonSupport
@[expose] public def lowFor (d : ℤ) : Fin 3 → ℤ :=
  if d = -2 then lowNeg else if d=4 then lowFour else low01
@[expose] public def posCap (n d : ℤ) : ℤ :=
  if d=0 then (2*n+2)/3 else if d=1 then (2*n-1)/3+2
  else if d = -2 then (2*n+1)/3 else 5

public theorem line_cap {I : Type*} [Fintype I] (c : I → Fin 3) (X : I → ℤ)
    (d : ℤ) (hn : 0<Fintype.card I)
    (hchoice : d=0 ∨ d=1 ∨ d= -2 ∨ (d=4 ∧ Fintype.card I=4))
    (hx : ∀ i, X i=0 ∨ X i=1)
    (hline : ∑ i,(lowFor d (c i)+3*X i)=d)
    (herr : ∀ a : Fin 3,
      let g : ℚ := (d-(Fintype.card I:ℤ)*lowFor d a:ℤ)/(3*(Fintype.card I:ℚ))
      let v := (lineCount c a:ℚ)*g
      v-1<(upperCount c X a:ℚ) ∧ (upperCount c X a:ℚ)<v+1) :
    (∑ i,max (lowFor d (c i)+3*X i) 0)≤posCap (Fintype.card I) d := by
  let n : ℤ := Fintype.card I
  let t : ℚ := (d:ℚ)/(n:ℚ)
  let k := lineCount c
  let x := upperCount c X
  let p := ∑ i,max (lowFor d (c i)+3*X i) 0
  have hN : 0<n := by change 0<(Fintype.card I:ℤ); exact_mod_cast hn
  have hNq : (0:ℚ)<(n:ℚ) := by exact_mod_cast hN
  have htn : (n:ℚ)*t=(d:ℚ) := by
    dsimp [t]
    rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt hNq)]
  have hk (a : Fin 3) : 0≤k a ∧ 0≤x a ∧ x a≤k a := by
    have h := line_count_bounds c X hx a
    exact ⟨le_trans h.1 h.2,h.1,h.2⟩
  have hs : k 0+k 1+k 2=n := by
    have h := line_count_total c
    rw [fin3_sum] at h
    exact h
  have hErr (a : Fin 3) :
      (k a:ℚ)*((t-(lowFor d a:ℚ))/3)-1<(x a:ℚ) ∧
      (x a:ℚ)<(k a:ℚ)*((t-(lowFor d a:ℚ))/3)+1 := by
    have he := herr a
    dsimp only at he
    have hr := ratio_eq n d (lowFor d a) hN
    dsimp [n] at hr
    push_cast at hr he
    rw [hr] at he
    exact he
  change p≤posCap n d
  rcases hchoice with h|h|h|⟨h,hn4⟩
  · subst d
    have ht : t=0 := by simp [t]
    have h0 := (hErr 0).2
    have h2 := (hErr 2).2
    rw [ht] at h0 h2
    norm_num [lowFor,low01] at h0 h2
    have hprof := profiles01 c X hx
    dsimp only at hprof
    have hline' : 3*(x 0+x 1+x 2)-2*k 1-k 2=0 := by
      exact hprof.1.symm.trans (by simpa [lowFor] using hline)
    have hp : p=3*x 0+x 1+2*x 2 := by simpa [p,lowFor,x] using hprof.2
    simpa [posCap] using zero_profile_bound n (k 0) (k 1) (k 2) (x 0) (x 1) (x 2) p
      (hk 0).1 (hk 1).1 (hk 2).1 hs (hk 0).2.1 h0
      (by linarith : (x 2:ℚ)<(k 2:ℚ)/3+1) hline' hp
  · subst d
    have ht : 0≤t := div_nonneg (by norm_num) hNq.le
    have h0 := (hErr 0).2
    have h1 := (hErr 1).1
    have h2 := (hErr 2).2
    norm_num [lowFor,low01] at h0 h1 h2
    have hprof := profiles01 c X hx
    dsimp only at hprof
    have hline' : 3*(x 0+x 1+x 2)-2*k 1-k 2=1 :=
      hprof.1.symm.trans (by simpa [lowFor] using hline)
    have hp : p=3*x 0+x 1+2*x 2 := by simpa [p,lowFor,x] using hprof.2
    simpa [posCap] using one_profile_bound n (k 0) (k 1) (k 2) (x 0) (x 1) (x 2) p t
      (hk 0).1 (hk 1).1 (hk 2).1 hs (hk 0).2.1 (hk 0).2.2 ht htn h0
      (by nlinarith : (k 1:ℚ)*((t+2)/3)-1<(x 1:ℚ))
      (by nlinarith : (x 2:ℚ)<(k 2:ℚ)*((t+1)/3)+1) hline' hp
  · subst d
    have ht : t≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hNq.le
    have h0 := (hErr 0).1
    have h2 := (hErr 2).2
    norm_num [lowFor,lowNeg] at h0 h2
    have hprof := profilesNeg c X hx
    dsimp only at hprof
    have hline' : 3*(x 0+x 1+x 2)-3*k 0-2*k 1-k 2= -2 :=
      hprof.1.symm.trans (by simpa [lowFor] using hline)
    have hp : p=x 1+2*x 2 := by simpa [p,lowFor,x] using hprof.2
    simpa [posCap] using neg_profile_bound n (k 0) (k 1) (k 2) (x 0) (x 1) (x 2) p t
      (hk 0).1 (hk 1).1 (hk 2).1 hs (hk 0).2.1 (hk 0).2.2 ht htn
      (by nlinarith : (k 0:ℚ)*((t+3)/3)-1<(x 0:ℚ))
      (by nlinarith : (x 2:ℚ)<(k 2:ℚ)*((t+1)/3)+1) hline' hp
  · subst d
    have ht : t=1 := by norm_num [t,n,hn4]
    have h1 := (hErr 1).2
    have h2 := (hErr 2).1
    rw [ht] at h1 h2
    norm_num [lowFor,lowFour] at h1 h2
    have hprof := profilesFour c X hx
    dsimp only at hprof
    have hline' : 3*(x 0+x 1+x 2)+k 1-k 2=4 :=
      hprof.1.symm.trans (by simpa [lowFor] using hline)
    have hp : p=3*x 0+k 1+3*x 1+2*x 2 := by simpa [p,lowFor,x,k] using hprof.2
    have hs' : k 0+k 1+k 2=4 := by simpa [n,hn4] using hs
    simpa [posCap] using four_profile_bound (k 0) (k 1) (k 2) (x 0) (x 1) (x 2) p
      (hk 0).1 (hk 1).1 (hk 2).1 hs' (hk 0).2.1 (hk 0).2.2 (hk 1).2.1 h1
      (by linarith : 2*(k 2:ℚ)/3-1<(x 2:ℚ)) hline' hp
end MyersonSupport

namespace MyersonSupport
@[expose] public def cat3 (a : ℤ) : Fin 3 := ⟨(a%3).toNat, by
  have h := Int.emod_nonneg a (by decide : (3:ℤ)≠0)
  have h' := Int.emod_lt_of_pos a (by decide : (0:ℤ)<3)
  omega⟩

public theorem cat3_val (a : ℤ) : ((cat3 a).val:ℤ)=a%3 := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg a (by decide))

public theorem fin3_cases (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by
  have h : k.val=0 ∨ k.val=1 ∨ k.val=2 := by have := k.isLt; omega
  rcases h with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem lowFor_res (d : ℤ) (k : Fin 3) : (lowFor d k)%3=(k.val:ℤ) := by
  rcases fin3_cases k with h|h|h <;> subst k <;>
    by_cases h1 : d= -2 <;> by_cases h2 : d=4 <;>
      norm_num [lowFor,low01,lowNeg,lowFour,h1,h2]

@[expose] public def ValidChoice (n d : ℤ) : Prop :=
  d=0 ∨ d=1 ∨ (d= -2 ∧ 2≤n) ∨ (d=4 ∧ n=4)

theorem lowFor_bounds (n d : ℤ) (hn : 0<n) (hd : ValidChoice n d) (k : Fin 3) :
    0≤d-n*lowFor d k ∧ d-n*lowFor d k≤3*n := by
  rcases hd with h|h|⟨h,hn'⟩|⟨h,hn'⟩ <;> subst d <;>
    rcases fin3_cases k with h|h|h <;> subst k <;>
      norm_num [lowFor,low01,lowNeg,lowFour] <;> omega

theorem cap_nonneg (n d : ℤ) (hn : 0<n) (hd : ValidChoice n d) :
    0≤posCap n d ∧ 0≤posCap n d-d := by
  rcases hd with h|h|⟨h,hn'⟩|⟨h,hn'⟩ <;> subst d <;> norm_num [posCap] <;> omega

public theorem represent_with_choice {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → I → ℤ) (d : ℤ)
    (hn : 0<Fintype.card I)
    (hd : ValidChoice (Fintype.card I:ℤ) d)
    (hr : ∀ i, (∑ j,A i j)%3=d%3)
    (hc : ∀ j, (∑ i,A i j)%3=d%3) :
    ∃ L R : List (Equiv.Perm I), Represents3 A L R ∧
      (L.length:ℤ)+(R.length:ℤ)=2*posCap (Fintype.card I:ℤ) d-d := by
  let n : ℤ := Fintype.card I
  let c (i j : I) := cat3 (A i j)
  have hN : 0<n := by change 0<(Fintype.card I:ℤ); exact_mod_cast hn
  have hres (i j : I) : (lowFor d (c i j))%3=(A i j)%3 := by
    rw [lowFor_res,cat3_val]
  have hchoice : d=0 ∨ d=1 ∨ d= -2 ∨ (d=4 ∧ Fintype.card I=4) := by
    rcases hd with h|h|⟨h,_⟩|⟨h,h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨h,by exact_mod_cast h4⟩))
  obtain ⟨X,B,hX,hX0,hX1,hB,hBA,hBr,hBc,hR,hC⟩ :=
    constant_category_lift A c (lowFor d) d hn hres hr hc
      (lowFor_bounds n d hN hd)
  have hpr (i : I) : (∑ j,max (B i j) 0)≤posCap n d := by
    simp only [hB]
    apply line_cap (c i) (X i) d hn hchoice (hX i)
    · simpa only [hB] using hBr i
    · exact hR i
  have hpc (j : I) : (∑ i,max (B i j) 0)≤posCap n d := by
    simp only [hB]
    apply line_cap (fun i=>c i j) (fun i=>X i j) d hn hchoice (fun i=>hX i j)
    · simpa only [hB] using hBc j
    · exact hC j
  let P := (posCap n d).toNat
  let Q := (posCap n d-d).toNat
  have hncap := cap_nonneg n d hN hd
  have hP : (P:ℤ)=posCap n d := Int.toNat_of_nonneg hncap.1
  have hQ : (Q:ℤ)=posCap n d-d := Int.toNat_of_nonneg hncap.2
  obtain ⟨L,R,hL,hR',hLR⟩ := padded_lift_decompose B d P Q
    (by rw [hP,hQ]; omega) hBr hBc
    (fun i=>by rw [hP]; exact hpr i)
    (fun j=>by rw [hP]; exact hpc j)
  refine ⟨L,R,?_,?_⟩
  · intro i j
    change ((L.map fun σ=>entry σ i j).sum-(R.map fun σ=>entry σ i j).sum)%3=_
    rw [hLR]
    exact hBA i j
  · rw [hL,hR']
    change (P:ℤ)+(Q:ℤ)=2*posCap n d-d
    rw [hP,hQ]
    omega

def chosenD (n s : ℤ) : ℤ :=
  if s=0 then 0 else if n=4 then 4 else if n%3=2 then -2 else 1

theorem chosen_bounds (n s : ℤ) (hn : 3≤n) (hs : s=0 ∨ s=1) :
    let d := chosenD n s
    d%3=s ∧ ValidChoice n d ∧
      2*posCap n d-d≤(3*n+1)/2 ∧ 2*posCap n d-d≤(4*n+2)/3+1 := by
  rcases hs with h|h <;> subst s
  · norm_num [chosenD,ValidChoice,posCap]
    omega
  · by_cases h4 : n=4
    · subst n
      norm_num [chosenD,ValidChoice,posCap]
    · by_cases hm : n%3=2
      · simp [chosenD,h4,hm,ValidChoice,posCap]
        omega
      · simp [chosenD,h4,hm,ValidChoice,posCap]
        have hmod : n%3=0 ∨ n%3=1 := by omega
        rcases hmod with hmod|hmod
        · have hval : (2*n-1)/3=2*(n/3)-1 := by omega
          rw [hval]
          omega
        · have hval : (2*n-1)/3=2*(n/3) := by omega
          rw [hval]
          have hm' : 2≤n/3 := by omega
          omega

theorem upper_nge3 (n : ℕ) (hn : 3≤n) (A : Fin n → Fin n → ℤ)
    (hA : SemiMagic3 A) :
    ∃ L R : List (Equiv.Perm (Fin n)), Represents3 A L R ∧
      L.length+R.length≤(3*n+1)/2 ∧ L.length+R.length≤(4*n+2)/3+1 := by
  obtain ⟨s,hr,hc⟩ := hA
  have h0 := hr (⟨0,by omega⟩ : Fin n)
  have hnon := Int.emod_nonneg (∑ j,A ⟨0,by omega⟩ j) (by decide : (3:ℤ)≠0)
  have hlt := Int.emod_lt_of_pos (∑ j,A ⟨0,by omega⟩ j) (by decide : (0:ℤ)<3)
  rw [h0] at hnon hlt
  have hs : s=0 ∨ s=1 ∨ s=2 := by omega
  have do_case (C : Fin n → Fin n → ℤ) (r : ℤ) (hs' : r=0 ∨ r=1)
      (hrow : ∀ i,(∑ j,C i j)%3=r) (hcol : ∀ j,(∑ i,C i j)%3=r) :
      ∃ L R : List (Equiv.Perm (Fin n)), Represents3 C L R ∧
        L.length+R.length≤(3*n+1)/2 ∧ L.length+R.length≤(4*n+2)/3+1 := by
    have h := chosen_bounds (n:ℤ) r (by exact_mod_cast hn) hs'
    dsimp only at h
    obtain ⟨L,R,hLR,hlen⟩ := represent_with_choice C (chosenD (n:ℤ) r)
      (by simp; omega) (by simpa using h.2.1)
      (fun i=>by rw [hrow i,h.1]) (fun j=>by rw [hcol j,h.1])
    simp only [Fintype.card_fin] at hlen
    refine ⟨L,R,hLR,?_,?_⟩
    · have hbound := h.2.2.1
      rw [← hlen] at hbound
      omega
    · have hbound := h.2.2.2
      rw [← hlen] at hbound
      omega
  rcases hs with h|h|h
  · exact do_case A s (Or.inl h) hr hc
  · exact do_case A s (Or.inr h) hr hc
  · let C (i j : Fin n) := -A i j
    have hrow (i : Fin n) : (∑ j,C i j)%3=1 := by
      simp only [C,sum_neg_distrib]
      have he := hr i
      omega
    have hcol (j : Fin n) : (∑ i,C i j)%3=1 := by
      simp only [C,sum_neg_distrib]
      have he := hc j
      omega
    obtain ⟨L,R,hLR,h1,h2⟩ := do_case C 1 (Or.inr rfl) hrow hcol
    refine ⟨R,L,?_,by omega,by omega⟩
    intro i j
    have he := hLR i j
    change (countEntry L i j-countEntry R i j)%3=(-A i j)%3 at he
    change (countEntry R i j-countEntry L i j)%3=(A i j)%3
    omega

end MyersonSupport

namespace MyersonSupport
section Small
variable {I : Type*} [Fintype I] [DecidableEq I]

def plusTerm (a : ℤ) (σ : Equiv.Perm I) : List (Equiv.Perm I) :=
  if a%3=1 then [σ] else []
def minusTerm (a : ℤ) (σ : Equiv.Perm I) : List (Equiv.Perm I) :=
  if a%3=2 then [σ] else []

theorem term_length (a : ℤ) (σ : Equiv.Perm I) :
    (plusTerm a σ).length+(minusTerm a σ).length≤1 := by
  by_cases h1 : a%3=1 <;> by_cases h2 : a%3=2 <;>
    simp_all [plusTerm,minusTerm]

theorem term_rep (a : ℤ) (σ : Equiv.Perm I) (i j : I) :
    (countEntry (plusTerm a σ) i j-countEntry (minusTerm a σ) i j)%3 =
      (a*entry σ i j)%3 := by
  have h : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  by_cases he : σ i=j
  · rcases h with h|h|h <;> simp [plusTerm,minusTerm,countEntry,entry,he,h]
  · simp [plusTerm,minusTerm,countEntry,entry,he]
    split <;> split <;> simp [he]

theorem count_append (L R : List (Equiv.Perm I)) (i j : I) :
    countEntry (L++R) i j=countEntry L i j+countEntry R i j := by
  simp [countEntry,List.sum_append]

theorem rep_two_terms (A : I → I → ℤ) (a b : ℤ) (σ τ : Equiv.Perm I)
    (h : ∀ i j,(a*entry σ i j+b*entry τ i j)%3=A i j%3) :
    ∃ L R : List (Equiv.Perm I), Represents3 A L R ∧ L.length+R.length≤2 := by
  let L := plusTerm a σ++plusTerm b τ
  let R := minusTerm a σ++minusTerm b τ
  refine ⟨L,R,?_,?_⟩
  · intro i j
    have ha := term_rep a σ i j
    have hb := term_rep b τ i j
    have hc := h i j
    change (countEntry L i j-countEntry R i j)%3=A i j%3
    simp only [L,R,count_append]
    omega
  · dsimp [L,R]
    simp only [List.length_append]
    have ha := term_length a σ
    have hb := term_length b τ
    omega
end Small

theorem fin2_cases (i : Fin 2) : i=0 ∨ i=1 := by
  have h : i.val=0 ∨ i.val=1 := by have := i.isLt; omega
  rcases h with h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem fin2_sum {R : Type*} [AddCommMonoid R] (f : Fin 2→R) :
    (∑ i,f i)=f 0+f 1 := by
  classical
  have hu : (univ : Finset (Fin 2))={0,1} := by
    ext i
    simpa using fin2_cases i
  rw [hu]
  norm_num [sum_insert]

theorem upper_one (A : Fin 1 → Fin 1 → ℤ) :
    ∃ L R : List (Equiv.Perm (Fin 1)), Represents3 A L R ∧ L.length+R.length≤1 := by
  let σ : Equiv.Perm (Fin 1) := Equiv.refl _
  let a := A 0 0
  refine ⟨plusTerm a σ,minusTerm a σ,?_,term_length a σ⟩
  intro i j
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i
  subst j
  have he := term_rep a σ 0 0
  simpa [a,σ,entry] using he

theorem upper_two (A : Fin 2 → Fin 2 → ℤ) (hA : SemiMagic3 A) :
    ∃ L R : List (Equiv.Perm (Fin 2)), Represents3 A L R ∧ L.length+R.length≤2 := by
  obtain ⟨s,hr,hc⟩ := hA
  have hrow := hr 0
  have hcol0 := hc 0
  have hcol1 := hc 1
  rw [fin2_sum] at hrow hcol0 hcol1
  have hoff : A 0 1%3=A 1 0%3 := by omega
  have hdiag : A 0 0%3=A 1 1%3 := by omega
  apply rep_two_terms A (A 0 0) (A 0 1) (Equiv.refl _) (Equiv.swap 0 1)
  intro i j
  rcases fin2_cases i with hi|hi <;> rcases fin2_cases j with hj|hj <;>
    subst i <;> subst j <;> norm_num [entry,Equiv.swap_apply_def] <;> omega

theorem upper_all (n : ℕ) (A : Fin n → Fin n → ℤ) (hA : SemiMagic3 A) :
    ∃ L R : List (Equiv.Perm (Fin n)), Represents3 A L R ∧
      L.length+R.length≤(3*n+1)/2 ∧ L.length+R.length≤(4*n+2)/3+1 := by
  by_cases hn : 3≤n
  · exact upper_nge3 n hn A hA
  · have h : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases h with h|h|h
    · subst n
      exact ⟨[],[],fun i=>Fin.elim0 i,by decide,by decide⟩
    · subst n
      obtain ⟨L,R,hLR,hlen⟩ := upper_one A
      exact ⟨L,R,hLR,by omega,by omega⟩
    · subst n
      obtain ⟨L,R,hLR,hlen⟩ := upper_two A hA
      exact ⟨L,R,hLR,by omega,by omega⟩
end MyersonSupport

namespace MyersonSupport
-- U4: literal F3 statement, with distinct nonzero coefficients on a finite support.
section Coefficients
variable {T : Type*} [DecidableEq T]
def coeffCount (L : List T) (t : T) : ℤ :=
  (L.map fun u=>if u=t then (1:ℤ) else 0).sum

theorem coeffCount_eval (L : List T) (S : Finset T) (f : T → ℤ)
    (hs : ∀ t∈L,t∈S) :
    (∑ t∈S,coeffCount L t*f t)=(L.map f).sum := by
  classical
  induction L with
  | nil => simp [coeffCount]
  | cons a L ih =>
    have ha : a∈S := hs a (by simp)
    have hL : ∀ t∈L,t∈S := fun t ht=>hs t (by simp [ht])
    have he (t : T) : coeffCount (a::L) t=(if a=t then 1 else 0)+coeffCount L t := by
      simp [coeffCount]
    simp only [he,add_mul,sum_add_distrib,ih hL,List.map_cons,List.sum_cons]
    have hx : (∑ t∈S,(if a=t then (1:ℤ) else 0)*f t)=f a := by
      calc
        _ = ∑ t∈S, if t=a then f t else 0 := by
          apply sum_congr rfl
          intro t _
          by_cases h : t=a
          · simp [h]
          · simp [h,Ne.symm h]
        _ = _ := by simp [ha]
    rw [hx]
end Coefficients

@[expose] public def SemiMagicF3 {I : Type*} [Fintype I] (A : I → I → ZMod 3) : Prop :=
  ∃ s : ZMod 3, (∀ i, ∑ j,A i j=s) ∧ (∀ j, ∑ i,A i j=s)

public theorem field_integer_lift {I : Type*} [Fintype I] (A : I → I → ZMod 3)
    (hA : SemiMagicF3 A) :
    ∃ B : I → I → ℤ, SemiMagic3 B ∧ ∀ i j,(B i j:ZMod 3)=A i j := by
  obtain ⟨s,hr,hc⟩ := hA
  let B (i j : I) : ℤ := (A i j).val
  have hB (i j : I) : (B i j:ZMod 3)=A i j := by
    simp [B,ZMod.natCast_zmod_val]
  have hs : ((s.val:ℤ):ZMod 3)=s := by simp [ZMod.natCast_zmod_val]
  refine ⟨B,⟨(s.val:ℤ)%3,?_,?_⟩,hB⟩
  · intro i
    apply (ZMod.intCast_eq_intCast_iff' (∑ j,B i j) (s.val:ℤ) 3).mp
    push_cast
    simp only [hB,hr,ZMod.natCast_zmod_val]
  · intro j
    apply (ZMod.intCast_eq_intCast_iff' (∑ i,B i j) (s.val:ℤ) 3).mp
    push_cast
    simp only [hB,hc,ZMod.natCast_zmod_val]

public theorem signed_to_field_support {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → I → ZMod 3) (B : I → I → ℤ)
    (hB : ∀ i j,(B i j:ZMod 3)=A i j)
    (L R : List (Equiv.Perm I)) (hLR : Represents3 B L R) :
    ∃ S : Finset (Equiv.Perm I), ∃ c : Equiv.Perm I → ZMod 3,
      S.card≤L.length+R.length ∧ (∀ σ∈S,c σ≠0) ∧
      ∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0) := by
  classical
  let T := (L++R).toFinset
  let c (σ : Equiv.Perm I) : ZMod 3 :=
    (coeffCount L σ-coeffCount R σ:ℤ)
  let S := T.filter fun σ=>c σ≠0
  have hTL (σ : Equiv.Perm I) (h : σ∈L) : σ∈T := by simp [T,h]
  have hTR (σ : Equiv.Perm I) (h : σ∈R) : σ∈T := by simp [T,h]
  have hcard : S.card≤L.length+R.length := by
    calc
      _ ≤ T.card := card_le_card (filter_subset _ _)
      _ ≤ (L++R).length := List.toFinset_card_le _
      _ = _ := List.length_append
  refine ⟨S,c,hcard,fun σ h=> (mem_filter.mp h).2,?_⟩
  intro i j
  have hEvalL := coeffCount_eval L T (fun σ=>entry σ i j) hTL
  have hEvalR := coeffCount_eval R T (fun σ=>entry σ i j) hTR
  have he : (∑ σ∈T,(coeffCount L σ-coeffCount R σ)*entry σ i j) =
      countEntry L i j-countEntry R i j := by
    simp [sub_mul,sum_sub_distrib,hEvalL,hEvalR,countEntry]
  have hcast := congrArg (fun z : ℤ => (z:ZMod 3)) he
  push_cast at hcast
  have hentry (σ : Equiv.Perm I) : (entry σ i j:ZMod 3)=(if σ i=j then 1 else 0) := by
    by_cases h : σ i=j <;> simp [entry,h]
  have hEval : (∑ σ∈T,c σ*(if σ i=j then 1 else 0)) =
      ((countEntry L i j-countEntry R i j:ℤ):ZMod 3) := by
    push_cast
    simpa [c,hentry] using hcast
  have hField : ((countEntry L i j-countEntry R i j:ℤ):ZMod 3)=(B i j:ZMod 3) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 3).mpr (hLR i j)
  have hfilter : (∑ σ∈S,c σ*(if σ i=j then 1 else 0)) =
      ∑ σ∈T,c σ*(if σ i=j then 1 else 0) := by
    dsimp [S]
    rw [sum_filter]
    apply sum_congr rfl
    intro σ _
    by_cases h : c σ=0 <;> simp [h]
  exact (hB i j).symm.trans (hField.symm.trans (hEval.symm.trans hfilter.symm))

theorem myerson_upper (n : ℕ) (A : Fin n → Fin n → ZMod 3) (hA : SemiMagicF3 A) :
    ∃ S : Finset (Equiv.Perm (Fin n)), ∃ c : Equiv.Perm (Fin n) → ZMod 3,
      S.card≤(3*n+1)/2 ∧ S.card≤(4*n+2)/3+1 ∧ (∀ σ∈S,c σ≠0) ∧
      ∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0) := by
  obtain ⟨B,hB,hcast⟩ := field_integer_lift A hA
  obtain ⟨L,R,hLR,h1,h2⟩ := upper_all n B hB
  obtain ⟨S,c,hcard,hc,hrep⟩ := signed_to_field_support A B hcast L R hLR
  exact ⟨S,c,hcard.trans h1,hcard.trans h2,hc,hrep⟩
end MyersonSupport

namespace MyersonSupportLiftBridge
open Finset BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

@[expose] public def mass (a : ℤ) : ℤ := if a=0 then 0 else 3-a
@[expose] public def pos (a x : ℤ) : ℤ := a*x
@[expose] public def neg (a x : ℤ) : ℤ := mass a*(1-x)
@[expose] public def two (a x : ℤ) : ℤ := if a=2 then x else 0
@[expose] public def Bit (a x : ℤ) : Prop := (x=0 ∨ x=1) ∧ (a=0 → x=0)

theorem cell_identity (a x : ℤ) (ha : 0≤a ∧ a≤2) (hx : Bit a x) :
    0≤pos a x ∧ 0≤neg a x ∧ pos a x-neg a x=3*x-mass a ∧
    pos a x=x+two a x ∧ (pos a x-neg a x)%3=a := by
  have h : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases hx with ⟨hx,h0⟩
  have hbad : ¬(a=0 ∧ x=1) := by
    intro he
    have hz := h0 he.1
    omega
  rcases h with h | h | h <;> rcases hx with hx | hx <;>
    first | exact False.elim (hbad ⟨h,hx⟩) | norm_num [h,hx,pos,neg,mass,two]

@[expose] public def Line (a x : I → ℤ) (u v : ℤ) (P Q : ℕ) : Prop :=
  3*((∑ i, x i)+u-v)=(∑ i, mass (a i))+(P:ℤ)-(Q:ℤ) ∧
  (∑ i, x i)+(∑ i, two (a i) (x i))+3*u≤(P:ℤ)

@[expose] public def Profile (A X : I → I → ℤ) (ur uc vr vc : I → ℤ) (P Q : ℕ) : Prop :=
  (∀ i j, Bit (A i j) (X i j)) ∧
  (∀ i, 0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i) ∧
  (∑ i, ur i)=(∑ j, uc j) ∧ (∑ i, vr i)=(∑ j, vc j) ∧
  (∀ i, Line (A i) (X i) (ur i) (vr i) P Q) ∧
  (∀ j, Line (fun i => A i j) (fun i => X i j) (uc j) (vc j) P Q)

theorem transport_int (r c : I → ℤ) (hr : ∀ i, 0≤r i) (hc : ∀ j, 0≤c j)
    (hs : (∑ i, r i)=(∑ j, c j)) :
    ∃ U : I → I → ℤ, (∀ i j, 0≤U i j) ∧
      (∀ i, ∑ j, U i j=r i) ∧ (∀ j, ∑ i, U i j=c j) := by
  have hh : ((∑ i, (r i).toNat : ℕ):ℤ)=((∑ j, (c j).toNat : ℕ):ℤ) := by
    push_cast
    simpa only [Int.toNat_of_nonneg,hr,hc] using hs
  have hn : (∑ i, (r i).toNat)=(∑ j, (c j).toNat) := by exact_mod_cast hh
  obtain ⟨U,hU,hR,hC⟩ := MyersonSupport.integer_transport (fun i => (r i).toNat) (fun j => (c j).toNat) hn
  exact ⟨U,hU,fun i => by simpa [Int.toNat_of_nonneg (hr i)] using hR i,
      fun j => by simpa [Int.toNat_of_nonneg (hc j)] using hC j⟩

theorem line_original (a x U V : I → ℤ) (P Q : ℕ)
    (ha : ∀ i, 0≤a i ∧ a i≤2) (hx : ∀ i, Bit (a i) (x i))
    (hU : ∀ i, 0≤U i) (hV : ∀ i, 0≤V i)
    (hline : Line a x (∑ i, U i) (∑ i, V i) P Q) :
    (∑ i, (pos (a i) (x i)+3*U i-(neg (a i) (x i)+3*V i)))=(P:ℤ)-(Q:ℤ) ∧
    (∑ i, max (pos (a i) (x i)+3*U i-(neg (a i) (x i)+3*V i)) 0)≤(P:ℤ) := by
  have h1 : (∑ i, (pos (a i) (x i)+3*U i-(neg (a i) (x i)+3*V i))) =
      3*((∑ i, x i)+(∑ i, U i)-(∑ i, V i))-(∑ i, mass (a i)) := by
    have he (i : I) : pos (a i) (x i)+3*U i-(neg (a i) (x i)+3*V i)=
        3*x i-mass (a i)+3*U i-3*V i := by
      linarith [(cell_identity _ _ (ha i) (hx i)).2.2.1]
    simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum]
    ring
  have h2 : (∑ i, (pos (a i) (x i)+3*U i)) =
      (∑ i, x i)+(∑ i, two (a i) (x i))+3*(∑ i, U i) := by
    have he (i : I) := (cell_identity _ _ (ha i) (hx i)).2.2.2.1
    simp only [sum_add_distrib,←mul_sum,he]
  constructor
  · linarith [hline.1]
  · calc
      _ ≤ ∑ i, (pos (a i) (x i)+3*U i) := by
        apply sum_le_sum
        intro i _
        have h := cell_identity _ _ (ha i) (hx i)
        apply max_le <;> linarith [h.1,h.2.1,hU i,hV i]
      _ ≤ _ := by rw [h2]; exact hline.2

public theorem profile_to_signed (A X : I → I → ℤ) (ur uc vr vc : I → ℤ) (P Q : ℕ)
    (ha : ∀ i j, 0≤A i j ∧ A i j≤2) (h : Profile A X ur uc vr vc P Q) :
    ∃ L R : List (Equiv.Perm I), L.length=P ∧ R.length=Q ∧
      ∀ i j, (MyersonSupport.countEntry L i j-MyersonSupport.countEntry R i j)%3=A i j := by
  obtain ⟨hb,hn,hu,hv,hr,hc⟩ := h
  obtain ⟨U,hU,hUr,hUc⟩ := transport_int ur uc (fun i => (hn i).1) (fun i => (hn i).2.1) hu
  obtain ⟨V,hV,hVr,hVc⟩ := transport_int vr vc (fun i => (hn i).2.2.1) (fun i => (hn i).2.2.2) hv
  let B (i j : I) := pos (A i j) (X i j)+3*U i j-(neg (A i j) (X i j)+3*V i j)
  have hR (i : I) := line_original (A i) (X i) (U i) (V i) P Q (ha i) (hb i) (hU i) (hV i) (by rw [hUr,hVr]; exact hr i)
  have hC (j : I) := line_original (fun i => A i j) (fun i => X i j) (fun i => U i j) (fun i => V i j) P Q
    (fun i => ha i j) (fun i => hb i j) (fun i => hU i j) (fun i => hV i j) (by rw [hUc,hVc]; exact hc j)
  obtain ⟨L,R,hL,hR',hB⟩ := MyersonSupport.padded_lift_decompose B ((P:ℤ)-(Q:ℤ)) P Q rfl
    (fun i => (hR i).1) (fun j => (hC j).1) (fun i => (hR i).2) (fun j => (hC j).2)
  refine ⟨L,R,hL,hR',fun i j => ?_⟩
  unfold MyersonSupport.countEntry
  rw [hB]
  have hcell := (cell_identity _ _ (ha i j) (hb i j)).2.2.2.2
  change (pos (A i j) (X i j)+3*U i j-(neg (A i j) (X i j)+3*V i j))%3=A i j
  omega

end MyersonSupportLiftBridge

namespace MyersonSupportLiftBridge
open Finset BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

-- Strip every signed integer cell to an adjacent representative, keeping
-- arbitrary multiples of three on either side. No bound on the repair.
@[expose] public def chosen (a p q : ℤ) : ℤ := if a≠0 ∧ 0<p-q then 1 else 0
def rem3 (a p q : ℤ) : ℤ :=
  (p-q-(pos a (chosen a p q)-neg a (chosen a p q)))/3
def plus3 (a p q : ℤ) : ℤ := max (rem3 a p q) 0
def minus3 (a p q : ℤ) : ℤ := max (-rem3 a p q) 0

theorem strip_cell (a p q : ℤ) (ha : 0≤a ∧ a≤2) (hp : 0≤p) (hq : 0≤q)
    (hr : (p-q)%3=a) :
    Bit a (chosen a p q) ∧ 0≤plus3 a p q ∧ 0≤minus3 a p q ∧
    pos a (chosen a p q)+3*plus3 a p q-(neg a (chosen a p q)+3*minus3 a p q)=p-q ∧
    pos a (chosen a p q)+3*plus3 a p q≤p := by
  have hh : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases hh with h | h | h <;> rw [h] at hr ⊢ <;>
    by_cases hpos : q<p <;>
    simp [Bit,chosen,plus3,minus3,rem3,pos,neg,mass,sub_pos,hpos] <;> omega

theorem line_from_signed (a p q : I → ℤ) (P Q : ℕ)
    (ha : ∀ i, 0≤a i ∧ a i≤2) (hp : ∀ i, 0≤p i) (hq : ∀ i, 0≤q i)
    (hr : ∀ i, (p i-q i)%3=a i)
    (hsP : (∑ i, p i)=(P:ℤ)) (hsQ : (∑ i, q i)=(Q:ℤ)) :
    Line a (fun i => chosen (a i) (p i) (q i))
       (∑ i, plus3 (a i) (p i) (q i)) (∑ i, minus3 (a i) (p i) (q i)) P Q := by
  let x (i : I) := chosen (a i) (p i) (q i)
  let u (i : I) := plus3 (a i) (p i) (q i)
  let v (i : I) := minus3 (a i) (p i) (q i)
  have h (i : I) := strip_cell (a i) (p i) (q i) (ha i) (hp i) (hq i) (hr i)
  have he (i : I) : 3*x i-mass (a i)+3*u i-3*v i=p i-q i := by
    have h1 := (cell_identity _ _ (ha i) (h i).1).2.2.1
    have h2 := (h i).2.2.2.1
    change pos (a i) (x i)-neg (a i) (x i)=3*x i-mass (a i) at h1
    change pos (a i) (x i)+3*u i-(neg (a i) (x i)+3*v i)=p i-q i at h2
    omega
  have hcap (i : I) : x i+two (a i) (x i)+3*u i≤p i := by
    have h1 := (cell_identity _ _ (ha i) (h i).1).2.2.2.1
    have h2 := (h i).2.2.2.2
    change pos (a i) (x i)=x i+two (a i) (x i) at h1
    change pos (a i) (x i)+3*u i≤p i at h2
    omega
  have hsum : (∑ i, (3*x i-mass (a i)+3*u i-3*v i))=∑ i, (p i-q i) :=
    sum_congr rfl (fun i _ => he i)
  have hc := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => hcap i)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,hsP,hsQ] at hsum hc
  change 3*((∑ i, x i)+(∑ i, u i)-(∑ i, v i))=(∑ i, mass (a i))+(P:ℤ)-(Q:ℤ) ∧
    (∑ i, x i)+(∑ i, two (a i) (x i))+3*(∑ i, u i)≤(P:ℤ)
  exact ⟨by omega,hc⟩

theorem signed_to_profile (A : I → I → ℤ) (P Q : ℕ) (ha : ∀ i j, 0≤A i j ∧ A i j≤2)
    (L R : List (Equiv.Perm I)) (hL : L.length=P) (hR : R.length=Q)
    (hres : ∀ i j, (MyersonSupport.countEntry L i j-MyersonSupport.countEntry R i j)%3=A i j) :
    ∃ X : I → I → ℤ, ∃ ur uc vr vc : I → ℤ, Profile A X ur uc vr vc P Q := by
  let p := MyersonSupport.countEntry L
  let q := MyersonSupport.countEntry R
  let X (i j : I) := chosen (A i j) (p i j) (q i j)
  let U (i j : I) := plus3 (A i j) (p i j) (q i j)
  let V (i j : I) := minus3 (A i j) (p i j) (q i j)
  have hp (i j : I) : 0≤p i j := MyersonSupport.count_nonneg L i j
  have hq (i j : I) : 0≤q i j := MyersonSupport.count_nonneg R i j
  have h (i j : I) := strip_cell (A i j) (p i j) (q i j) (ha i j) (hp i j) (hq i j) (hres i j)
  have hn (i j : I) : 0≤U i j ∧ 0≤V i j := ⟨(h i j).2.1,(h i j).2.2.1⟩
  have hpr (i : I) : (∑ j, p i j)=(P:ℤ) := by simp [p,MyersonSupport.count_row,hL]
  have hpc (j : I) : (∑ i, p i j)=(P:ℤ) := by simp [p,MyersonSupport.count_col,hL]
  have hqr (i : I) : (∑ j, q i j)=(Q:ℤ) := by simp [q,MyersonSupport.count_row,hR]
  have hqc (j : I) : (∑ i, q i j)=(Q:ℤ) := by simp [q,MyersonSupport.count_col,hR]
  refine ⟨X,fun i => ∑ j, U i j,fun j => ∑ i, U i j,
    fun i => ∑ j, V i j,fun j => ∑ i, V i j,?_,?_,sum_comm,sum_comm,?_,?_⟩
  · exact fun i j => (h i j).1
  · intro i
    exact ⟨sum_nonneg (fun j _ => (hn i j).1),sum_nonneg (fun j _ => (hn j i).1),
      sum_nonneg (fun j _ => (hn i j).2),sum_nonneg (fun j _ => (hn j i).2)⟩
  · intro i
    exact line_from_signed (A i) (p i) (q i) P Q (ha i) (hp i) (hq i) (hres i) (hpr i) (hqr i)
  · intro j
    exact line_from_signed (fun i => A i j) (fun i => p i j) (fun i => q i j) P Q
      (fun i => ha i j) (fun i => hp i j) (fun i => hq i j) (fun i => hres i j) (hpc j) (hqc j)

theorem exact_profile_iff_signed (A : I → I → ℤ) (P Q : ℕ) (ha : ∀ i j, 0≤A i j ∧ A i j≤2) :
    (∃ X : I → I → ℤ, ∃ ur uc vr vc : I → ℤ, Profile A X ur uc vr vc P Q) ↔
    (∃ L R : List (Equiv.Perm I), L.length=P ∧ R.length=Q ∧
      ∀ i j, (MyersonSupport.countEntry L i j-MyersonSupport.countEntry R i j)%3=A i j) := by
  constructor
  · rintro ⟨X,ur,uc,vr,vc,h⟩
    exact profile_to_signed A X ur uc vr vc P Q ha h
  · rintro ⟨L,R,hL,hR,hres⟩
    exact signed_to_profile A P Q ha L R hL hR hres

end MyersonSupportLiftBridge

namespace MyersonSupportLiftBridge
open Finset BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

@[expose] public def target (a : I → ℤ) (P Q : ℕ) : ℤ := ((∑ i, mass (a i))+(P:ℤ)-(Q:ℤ))/3

public theorem target_exact (a : I → ℤ) (P Q : ℕ)
    (ha : ∀ i, 0≤a i ∧ a i≤2)
    (hres : (∑ i, a i)%3=((P:ℤ)-(Q:ℤ))%3) :
    3*target a P Q=(∑ i, mass (a i))+(P:ℤ)-(Q:ℤ) := by
  have he (i : I) : mass (a i)+a i=3*(if a i=0 then 0 else 1) := by
    have hh := ha i
    unfold mass
    split <;> omega
  have hs : (∑ i, (mass (a i)+a i))=3*∑ i, (if a i=0 then (0:ℤ) else 1) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => he i)
  rw [sum_add_distrib] at hs
  unfold target
  omega

public theorem line_iff_adjusted (a x : I → ℤ) (u v : ℤ) (P Q : ℕ)
    (ha : ∀ i, 0≤a i ∧ a i≤2)
    (hres : (∑ i, a i)%3=((P:ℤ)-(Q:ℤ))%3) :
    Line a x u v P Q ↔
      (∑ i, x i)=target a P Q+v-u ∧
      (∑ i, two (a i) (x i))≤(P:ℤ)-target a P Q-2*u-v := by
  have he := target_exact a P Q ha hres
  unfold Line
  constructor
  · intro h
    exact ⟨by omega,by omega⟩
  · intro h
    exact ⟨by omega,by omega⟩

@[expose] public def ReserveLine (a x : I → ℤ) (k : ℤ) (P Q : ℕ) : Prop :=
    target a P Q≤(∑ i, x i) ∧ (∑ i, x i)≤target a P Q+k ∧
    (∑ i, two (a i) (x i))≤(P:ℤ)-target a P Q-k

theorem reserve_line_to_profile (a x : I → ℤ) (k : ℤ) (P Q : ℕ)
    (ha : ∀ i, 0≤a i ∧ a i≤2)
    (hres : (∑ i, a i)%3=((P:ℤ)-(Q:ℤ))%3)
    (h : ReserveLine a x k P Q) :
    0≤(∑ i, x i)-target a P Q ∧
    Line a x 0 ((∑ i, x i)-target a P Q) P Q := by
  obtain ⟨hl,hu,ht⟩ := h
  refine ⟨by omega,?_⟩
  apply (line_iff_adjusted a x 0 _ P Q ha hres).2
  exact ⟨by omega,by omega⟩

public theorem reserve_to_signed (A X : I → I → ℤ) (kr kc : I → ℤ) (P Q : ℕ)
    (ha : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hresR : ∀ i, (∑ j, A i j)%3=((P:ℤ)-(Q:ℤ))%3)
    (hresC : ∀ j, (∑ i, A i j)%3=((P:ℤ)-(Q:ℤ))%3)
    (hx : ∀ i j, Bit (A i j) (X i j))
    (hR : ∀ i, ReserveLine (A i) (X i) (kr i) P Q)
    (hC : ∀ j, ReserveLine (fun i => A i j) (fun i => X i j) (kc j) P Q) :
    ∃ L R : List (Equiv.Perm I), L.length=P ∧ R.length=Q ∧
      ∀ i j, (MyersonSupport.countEntry L i j-MyersonSupport.countEntry R i j)%3=A i j := by
  let vr (i : I) := (∑ j, X i j)-target (A i) P Q
  let vc (j : I) := (∑ i, X i j)-target (fun i => A i j) P Q
  have hr (i : I) := reserve_line_to_profile (A i) (X i) (kr i) P Q (ha i) (hresR i) (hR i)
  have hc (j : I) := reserve_line_to_profile (fun i => A i j) (fun i => X i j) (kc j) P Q
    (fun i => ha i j) (hresC j) (hC j)
  have htr : 3*(∑ i, target (A i) P Q) = (∑ i, ∑ j, mass (A i j))+
      (Fintype.card I:ℤ)*((P:ℤ)-(Q:ℤ)) := by
    rw [mul_sum]
    have he (i : I) := target_exact (A i) P Q (ha i) (hresR i)
    simp only [he,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  have htc : 3*(∑ j, target (fun i => A i j) P Q) = (∑ j, ∑ i, mass (A i j))+
      (Fintype.card I:ℤ)*((P:ℤ)-(Q:ℤ)) := by
    rw [mul_sum]
    have he (j : I) := target_exact (fun i => A i j) P Q (fun i => ha i j) (hresC j)
    simp only [he,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  have hsum : (∑ i, vr i)=(∑ j, vc j) := by
    unfold vr vc
    rw [sum_sub_distrib,sum_sub_distrib]
    rw [sum_comm (f:=X)]
    rw [sum_comm (f:=fun i j => mass (A i j))] at htr
    omega
  apply profile_to_signed A X (fun _ => 0) (fun _ => 0) vr vc P Q ha
  exact ⟨hx,fun i => ⟨le_refl 0,le_refl 0,(hr i).1,(hc i).1⟩,rfl,hsum,
    fun i => (hr i).2,fun j => (hc j).2⟩

end MyersonSupportLiftBridge

namespace MyersonSupportLiftBridge
open Finset BigOperators

section EndpointQuota
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

-- Endpoint allocation via Hall on quota slots. Each token is used exactly once.
theorem endpoint_quota (src dst : E → V) (q : V → ℕ)
    (htot : ∑ v, q v = Fintype.card E)
    (hcut : ∀ S : Finset V, (∑ v ∈ S, q v) ≤
      (univ.filter (fun e => src e ∈ S ∨ dst e ∈ S)).card) :
    ∃ f : E → V, (∀ e, f e=src e ∨ f e=dst e) ∧
      ∀ v, ∑ e, (if f e=v then (1:ℕ) else 0)=q v := by
  classical
  let t (s : Σ v : V, Fin (q v)) : Finset E :=
    univ.filter (fun e => src e=s.1 ∨ dst e=s.1)
  have hHall (A : Finset (Σ v : V, Fin (q v))) :
      A.card≤(A.biUnion t).card := by
    let S := A.image Sigma.fst
    have hsub : A ⊆ univ.filter (fun s => s.1 ∈ S) := by
      intro s hs
      exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨s,hs,rfl⟩⟩
    have hcard : (univ.filter (fun s : Σ v : V, Fin (q v) => s.1∈S)).card =
        ∑ v ∈ S, q v := by
      calc
        _ = ∑ s : Σ v : V, Fin (q v), (if s.1∈S then (1:ℕ) else 0) := by
          rw [←sum_filter]; simp
        _ = ∑ v : V, if v∈S then q v else 0 := by
          rw [Fintype.sum_sigma]
          apply sum_congr rfl
          intro v _
          by_cases hv : v∈S <;> simp [hv]
        _ = _ := by rw [←sum_filter]; simp
    have hN : A.biUnion t = univ.filter (fun e => src e∈S ∨ dst e∈S) := by
      ext e
      simp only [mem_biUnion,mem_filter,mem_univ,true_and,t,S,mem_image]
      constructor
      · rintro ⟨s,hs,h⟩
        rcases h with h | h
        · exact Or.inl ⟨s,hs,h.symm⟩
        · exact Or.inr ⟨s,hs,h.symm⟩
      · rintro (⟨s,hs,h⟩ | ⟨s,hs,h⟩)
        · exact ⟨s,hs,Or.inl h.symm⟩
        · exact ⟨s,hs,Or.inr h.symm⟩
    rw [hN]
    exact (card_le_card hsub).trans (hcard ▸ hcut S)
  obtain ⟨g,hg,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hcard : Fintype.card (Σ v : V, Fin (q v))=Fintype.card E := by
    simpa [Fintype.card_sigma] using htot
  let eqv : (Σ v : V, Fin (q v)) ≃ E :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard⟩)
  let f (e : E) := (eqv.symm e).1
  refine ⟨f,?_,?_⟩
  · intro e
    have h := hmem (eqv.symm e)
    change eqv (eqv.symm e) ∈ t (eqv.symm e) at h
    rw [Equiv.apply_symm_apply] at h
    have hh : src e=f e ∨ dst e=f e := (mem_filter.mp h).2
    exact hh.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  · intro v
    have he := Equiv.sum_comp eqv (fun e : E => if f e=v then (1:ℕ) else 0)
    have he' : (∑ s : Σ v : V, Fin (q v), if s.1=v then (1:ℕ) else 0)=
        ∑ e : E, if f e=v then (1:ℕ) else 0 := by
      simpa [f] using he
    rw [←he',Fintype.sum_sigma]
    calc
      (∑ u : V, ∑ _ : Fin (q u), if u=v then (1:ℕ) else 0) =
          ∑ u : V, if u=v then q u else 0 := by
        apply sum_congr rfl
        intro u _
        by_cases h : u=v <;> simp [h]
      _ = q v := by simp

end EndpointQuota
end MyersonSupportLiftBridge

namespace MyersonSupportLiftBridge
open Finset BigOperators

section CutFlow
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

def outgoing (src : E → V) (cap : E → ℕ) (v : V) : ℤ :=
  ∑ e, if src e=v then (cap e:ℤ) else 0
def incomingCut (src dst : E → V) (cap : E → ℕ) (S : Finset V) : ℤ :=
  ∑ e, if src e∉S ∧ dst e∈S then (cap e:ℤ) else 0
@[expose] public def balance (src dst : E → V) (x : E → ℤ) (v : V) : ℤ :=
  (∑ e, if src e=v then x e else 0)-(∑ e, if dst e=v then x e else 0)

theorem outgoing_subset (src : E → V) (cap : E → ℕ) (S : Finset V) :
    (∑ v∈S, outgoing src cap v)=∑ e, if src e∈S then (cap e:ℤ) else 0 := by
  classical
  unfold outgoing
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : src e∈S <;> simp [h]

theorem incidence_identity (src dst : E → V) (cap : E → ℕ) (S : Finset V) :
    (∑ e, if src e∈S ∨ dst e∈S then (cap e:ℤ) else 0)=
      (∑ v∈S, outgoing src cap v)+incomingCut src dst cap S := by
  rw [outgoing_subset]
  unfold incomingCut
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h1 : src e∈S <;> by_cases h2 : dst e∈S <;> simp [h1,h2]

-- Integral feasible flow from all incoming-cut inequalities. No LP or
-- max-flow algorithm postulate: reduce to the endpoint quota theorem.
theorem flow_of_cuts (src dst : E → V) (cap : E → ℕ) (b : V → ℤ)
    (hbal : ∑ v, b v=0)
    (hcut : ∀ S : Finset V, -(∑ v∈S, b v) ≤ incomingCut src dst cap S) :
    ∃ x : E → ℤ, (∀ e, 0≤x e ∧ x e≤(cap e:ℤ)) ∧
      ∀ v, balance src dst x v=b v := by
  classical
  let q (v : V) := (outgoing src cap v-b v).toNat
  have hqnn (v : V) : 0≤outgoing src cap v-b v := by
    have h := hcut (univ.erase v)
    have hb := sum_erase_add (s:=univ) b (mem_univ v)
    rw [hbal] at hb
    have hc : incomingCut src dst cap (univ.erase v)≤outgoing src cap v := by
      unfold incomingCut outgoing
      apply sum_le_sum
      intro e _
      by_cases hs : src e=v <;> by_cases hd : dst e=v <;> simp [hs,hd]
    omega
  have hq (v : V) : (q v:ℤ)=outgoing src cap v-b v := Int.toNat_of_nonneg (hqnn v)
  let Tok := Σ e : E, Fin (cap e)
  have htot : (∑ v, q v)=Fintype.card Tok := by
    have h : ((∑ v, q v:ℕ):ℤ)=(Fintype.card Tok:ℤ) := by
      push_cast
      rw [Fintype.card_sigma]
      push_cast
      simp only [hq,sum_sub_distrib,hbal,sub_zero,Fintype.card_fin]
      simpa using outgoing_subset src cap (univ : Finset V)
    exact_mod_cast h
  have hHall (S : Finset V) : (∑ v∈S, q v)≤
      (univ.filter (fun e : Tok => src e.1∈S ∨ dst e.1∈S)).card := by
    have hcard : (univ.filter (fun e : Tok => src e.1∈S ∨ dst e.1∈S)).card =
        ∑ e, if src e∈S ∨ dst e∈S then cap e else 0 := by
      calc
        _ = ∑ e : Tok, if src e.1∈S ∨ dst e.1∈S then (1:ℕ) else 0 := by
          rw [←sum_filter]; simp
        _ = _ := by
          unfold Tok
          rw [Fintype.sum_sigma]
          apply sum_congr rfl
          intro e _
          by_cases h : src e∈S ∨ dst e∈S <;> simp [h]
    rw [hcard]
    have h : ((∑ v∈S, q v:ℕ):ℤ)≤((∑ e, if src e∈S ∨ dst e∈S then cap e else 0:ℕ):ℤ) := by
      push_cast
      simp only [hq,sum_sub_distrib,apply_ite,Nat.cast_zero]
      rw [incidence_identity]
      have hh := hcut S
      omega
    exact_mod_cast h
  obtain ⟨f,hf,hfq⟩ := endpoint_quota (fun e : Tok => src e.1) (fun e : Tok => dst e.1) q htot hHall
  let x (e : E) : ℤ := ∑ i : Fin (cap e), if f ⟨e,i⟩=dst e then 1 else 0
  have hx (e : E) : 0≤x e ∧ x e≤(cap e:ℤ) := by
    constructor
    · exact sum_nonneg (fun i _ => by split <;> omega)
    · have h : x e≤∑ _i : Fin (cap e), (1:ℤ) :=
        sum_le_sum (fun i _ => by split <;> omega)
      simpa using h
  refine ⟨x,hx,fun v => ?_⟩
  have hcount : (∑ e : Tok, if f e=v then (1:ℤ) else 0)=(q v:ℤ) := by
    exact_mod_cast hfq v
  unfold Tok at hcount
  rw [Fintype.sum_sigma] at hcount
  have he (e : E) :
      (∑ i : Fin (cap e), if f ⟨e,i⟩=v then (1:ℤ) else 0)=
        (if src e=v then (cap e:ℤ) else 0)-
        (if src e=v then x e else 0)+(if dst e=v then x e else 0) := by
    by_cases hs : src e=v
    · by_cases hd : dst e=v
      · have h : ∀ i : Fin (cap e), f ⟨e,i⟩=v := by
          intro i
          rcases hf ⟨e,i⟩ with h | h
          · exact h.trans hs
          · exact h.trans hd
        simp [h,hs,hd]
      · have h (i : Fin (cap e)) : (if f ⟨e,i⟩=v then (1:ℤ) else 0)=
            1-(if f ⟨e,i⟩=dst e then (1:ℤ) else 0) := by
          rcases hf ⟨e,i⟩ with hh | hh
          · change f ⟨e,i⟩=src e at hh
            have hne : src e≠dst e := fun he => hd (he.symm.trans hs)
            simp [hh,hs,hne,Ne.symm hd]
          · change f ⟨e,i⟩=dst e at hh
            simp [hh,hd]
        simp [h,hs,hd,x,sum_sub_distrib]
    · by_cases hd : dst e=v
      · simp [hs,hd,x]
      · have h : ∀ i : Fin (cap e), f ⟨e,i⟩≠v := by
          intro i hi
          rcases hf ⟨e,i⟩ with hh | hh
          · exact hs (hh.symm.trans hi)
          · exact hd (hh.symm.trans hi)
        simp [h,hs,hd]
  simp only [he,sum_add_distrib,sum_sub_distrib,hq] at hcount
  unfold balance
  unfold outgoing at hcount
  omega

end CutFlow
end MyersonSupportLiftBridge

namespace MyersonSupportLiftBridge
open Finset BigOperators
section LowerBounds
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]

@[expose] public def outCut (src dst : E → V) (x : E → ℤ) (S : Finset V) : ℤ :=
  ∑ e, if src e∈S ∧ dst e∉S then x e else 0
@[expose] public def inCut (src dst : E → V) (x : E → ℤ) (S : Finset V) : ℤ :=
  ∑ e, if src e∉S ∧ dst e∈S then x e else 0

theorem weighted_subset (src : E → V) (x : E → ℤ) (S : Finset V) :
    (∑ v∈S, ∑ e, if src e=v then x e else 0)=∑ e, if src e∈S then x e else 0 := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : src e∈S <;> simp [h]

public theorem balance_cut (src dst : E → V) (x : E → ℤ) (S : Finset V) :
    (∑ v∈S, balance src dst x v)=outCut src dst x S-inCut src dst x S := by
  unfold balance outCut inCut
  rw [sum_sub_distrib,weighted_subset,weighted_subset,←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h1 : src e∈S <;> by_cases h2 : dst e∈S <;> simp [h1,h2]

theorem balance_total (src dst : E → V) (x : E → ℤ) : (∑ v, balance src dst x v)=0 := by
  rw [balance_cut src dst x univ]
  simp [outCut,inCut]

theorem balance_add (src dst : E → V) (x y : E → ℤ) (v : V) :
    balance src dst (fun e => x e+y e) v=balance src dst x v+balance src dst y v := by
  have he (s : E → V) (e : E) :
      (if s e=v then x e+y e else 0)=(if s e=v then x e else 0)+(if s e=v then y e else 0) := by
    split <;> simp
  simp only [balance,he,sum_add_distrib]
  ring

public theorem bounded_flow_of_cuts (src dst : E → V) (lo hi : E → ℕ) (b : V → ℤ)
    (hlh : ∀ e, lo e≤hi e) (hb : ∑ v, b v=0)
    (hcut : ∀ S : Finset V, -(∑ v∈S, b v)+outCut src dst (fun e => (lo e:ℤ)) S
        ≤ inCut src dst (fun e => (hi e:ℤ)) S) :
    ∃ x : E → ℤ, (∀ e, (lo e:ℤ)≤x e ∧ x e≤(hi e:ℤ)) ∧
      ∀ v, balance src dst x v=b v := by
  let c (e : E) := hi e-lo e
  let l (e : E) : ℤ := lo e
  let d (v : V) := b v-balance src dst l v
  have hd : ∑ v, d v=0 := by
    unfold d
    rw [sum_sub_distrib,hb,balance_total,sub_zero]
  have hcd (S : Finset V) : incomingCut src dst c S =
      inCut src dst (fun e => (hi e:ℤ)) S-inCut src dst l S := by
    unfold incomingCut inCut
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases h : src e∉S ∧ dst e∈S <;> simp [h,c,l,Nat.cast_sub (hlh e)]
  have hh (S : Finset V) : -(∑ v∈S, d v) ≤ incomingCut src dst c S := by
    unfold d
    rw [sum_sub_distrib,balance_cut,hcd]
    exact (by have h := hcut S; change -(∑ v∈S, b v)+outCut src dst l S≤_ at h; omega)
  obtain ⟨y,hy,hyb⟩ := flow_of_cuts src dst c d hd hh
  refine ⟨fun e => l e+y e,?_,?_⟩
  · intro e
    have h := hy e
    have hc : (c e:ℤ)=(hi e:ℤ)-(lo e:ℤ) := Nat.cast_sub (hlh e)
    change (lo e:ℤ)≤(lo e:ℤ)+y e ∧ (lo e:ℤ)+y e≤(hi e:ℤ)
    omega
  · intro v
    rw [balance_add,hyb]
    unfold d
    ring

theorem cuts_of_bounded_flow (src dst : E → V) (lo hi : E → ℕ) (b : V → ℤ)
    (x : E → ℤ) (hx : ∀ e, (lo e:ℤ)≤x e ∧ x e≤(hi e:ℤ))
    (hbal : ∀ v, balance src dst x v=b v) (S : Finset V) :
    -(∑ v∈S, b v)+outCut src dst (fun e => (lo e:ℤ)) S
      ≤ inCut src dst (fun e => (hi e:ℤ)) S := by
  have hh : (∑ v∈S, b v)=outCut src dst x S-inCut src dst x S := by
    rw [←balance_cut]
    exact sum_congr rfl (fun v _ => (hbal v).symm)
  have hlo : outCut src dst (fun e => (lo e:ℤ)) S≤outCut src dst x S := by
    unfold outCut
    apply sum_le_sum
    intro e _
    split <;> simp [(hx e).1]
  have hhi : inCut src dst x S ≤ inCut src dst (fun e => (hi e:ℤ)) S := by
    unfold inCut
    apply sum_le_sum
    intro e _
    split <;> simp [(hx e).2]
  omega

public theorem bounded_flow_iff_cuts (src dst : E → V) (lo hi : E → ℕ) (b : V → ℤ)
    (hlh : ∀ e, lo e≤hi e) (hb : ∑ v, b v=0) :
    (∃ x : E → ℤ, (∀ e, (lo e:ℤ)≤x e ∧ x e≤(hi e:ℤ)) ∧
      ∀ v, balance src dst x v=b v) ↔
    (∀ S : Finset V, -(∑ v∈S, b v)+outCut src dst (fun e => (lo e:ℤ)) S
        ≤ inCut src dst (fun e => (hi e:ℤ)) S) := by
  constructor
  · rintro ⟨x,hx,hb⟩ S
    exact cuts_of_bounded_flow src dst lo hi b x hx hb S
  · exact bounded_flow_of_cuts src dst lo hi b hlh hb

-- The two directional lower-bound flows glue, using a return arc
-- sufficiently large to cover the only cut on which both lower families pay.
theorem glue_two_circulations (src dst : E → V) (lo1 lo2 hi : E → ℕ)
    (s t : V) (ret : E)
    (hrsrc : src ret=t) (hrdst : dst ret=s)
    (hrcap : (∑ e, lo1 e)+(∑ e, lo2 e)≤hi ret)
    (hsrc : ∀ e, 0<lo1 e → src e=s)
    (hdst : ∀ e, 0<lo2 e → dst e=t)
    (x1 x2 : E → ℤ)
    (hx1 : ∀ e, (lo1 e:ℤ)≤x1 e ∧ x1 e≤(hi e:ℤ))
    (hx2 : ∀ e, (lo2 e:ℤ)≤x2 e ∧ x2 e≤(hi e:ℤ))
    (hb1 : ∀ v, balance src dst x1 v=0)
    (hb2 : ∀ v, balance src dst x2 v=0) :
    ∃ x : E → ℤ, (∀ e, ((max (lo1 e) (lo2 e) : ℕ):ℤ)≤x e ∧ x e≤(hi e:ℤ)) ∧
      ∀ v, balance src dst x v=0 := by
  classical
  let l (e : E) := max (lo1 e) (lo2 e)
  have hlh (e : E) : l e≤hi e := by
    have h1 := hx1 e
    have h2 := hx2 e
    apply max_le <;> omega
  apply bounded_flow_of_cuts src dst l hi (fun _ => 0) hlh (by simp)
  intro S
  simp only [sum_const_zero,neg_zero,zero_add]
  have hc1 := cuts_of_bounded_flow src dst lo1 hi (fun _ => 0) x1 hx1 hb1 S
  have hc2 := cuts_of_bounded_flow src dst lo2 hi (fun _ => 0) x2 hx2 hb2 S
  simp only [sum_const_zero,neg_zero,zero_add] at hc1 hc2
  by_cases hs : s∈S
  · by_cases ht : t∈S
    · have he : outCut src dst (fun e => (l e:ℤ)) S=outCut src dst (fun e => (lo1 e:ℤ)) S := by
        unfold outCut
        apply sum_congr rfl
        intro e _
        by_cases h : src e∈S ∧ dst e∉S
        · have hz : lo2 e=0 := by
            by_contra hn
            exact h.2 (by simpa [hdst e (by omega)] using ht)
          simp [h,l,hz]
        · simp [h]
      rw [he]
      exact hc1
    · have hlo : outCut src dst (fun e => (l e:ℤ)) S≤(∑ e, (lo1 e:ℤ))+(∑ e, (lo2 e:ℤ)) := by
        unfold outCut
        rw [←sum_add_distrib]
        apply sum_le_sum
        intro e _
        have h1 : l e≤lo1 e+lo2 e := max_le (by omega) (by omega)
        have h2 : (l e:ℤ)≤(lo1 e:ℤ)+(lo2 e:ℤ) := by exact_mod_cast h1
        by_cases hh : src e∈S ∧ dst e∉S
        · simpa only [if_pos hh] using h2
        · simp [hh] <;> omega
      have hret : (hi ret:ℤ) ≤ inCut src dst (fun e => (hi e:ℤ)) S := by
        unfold inCut
        have hh := single_le_sum (s:=univ) (f:=fun e => if src e∉S ∧ dst e∈S then (hi e:ℤ) else 0)
          (fun e _ => by split <;> omega) (mem_univ ret)
        simpa [hrsrc,hrdst,hs,ht] using hh
      have hcap : (∑ e, (lo1 e:ℤ))+(∑ e, (lo2 e:ℤ))≤(hi ret:ℤ) := by exact_mod_cast hrcap
      omega
  · have he : outCut src dst (fun e => (l e:ℤ)) S=outCut src dst (fun e => (lo2 e:ℤ)) S := by
      unfold outCut
      apply sum_congr rfl
      intro e _
      by_cases h : src e∈S ∧ dst e∉S
      · have hz : lo1 e=0 := by
          by_contra hn
          exact hs (by simpa [hsrc e (by omega)] using h.1)
        simp [h,l,hz]
      · simp [h]
    rw [he]
    exact hc2

end LowerBounds
end MyersonSupportLiftBridge

open Finset BigOperators
namespace MyersonSupportReserveCut

@[expose] public def I (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

public theorem ind_bounds (p : Prop) [Decidable p] : 0 ≤ I p ∧ I p ≤ 1 := by
  unfold I
  split <;> omega

@[expose] public def k (z : ℤ) : ℤ := if z ≤ 1 then 0 else (z+2)/3
@[expose] public def w (z : ℤ) : ℤ := 2*z-3*k z

public theorem k_w (z : ℤ) (hz : 0 ≤ z) :
    0 ≤ 3*k z ∧ z-1 ≤ 3*k z ∧ 0 ≤ w z ∧ z ≤ 2*w z ∧ (0<z → 1≤w z) := by
  unfold w k
  split <;> omega

@[expose] public def raw (v r c : ℤ) : ℤ :=
  if v=0 then 0 else if v=1 then
    I (1≤r ∧ 1≤c)+2*I (r=0 ∧ c=0)
  else 2*I (r=2 ∧ c=2)+I (r≤1 ∧ c≤1)

@[expose] public def base (v : ℤ) : ℤ := if v=1 then 2 else if v=2 then 1 else 0

theorem raw_nn (v r c : ℤ) : 0≤raw v r c := by
  unfold raw I
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem local_rectangle (v r c : ℤ)
    (hv : 0≤v ∧ v≤2) (hr : 0≤r ∧ r≤2) (hc : 0≤c ∧ c≤2) :
    I (r=0)*I (c=0)+I (r=1)*I (c=1) ≤
    raw v r c + I (v=0 ∧ r=0 ∧ c=0) + I (v=0 ∧ r=1 ∧ c=1) := by
  have vv : v=0 ∨ v=1 ∨ v=2 := by omega
  have rr : r=0 ∨ r=1 ∨ r=2 := by omega
  have cc : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases vv with hv | hv | hv <;> rcases rr with hr | hr | hr <;>
    rcases cc with hc | hc | hc <;> norm_num [hv,hr,hc,raw,I]

theorem local_row0 (v c : ℤ) (hv : 0≤v ∧ v≤2) (hc : 0≤c ∧ c≤2) :
    base v - 2*I (c≠0) ≤ raw v 0 c := by
  have vv : v=0 ∨ v=1 ∨ v=2 := by omega
  have cc : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases vv with hv | hv | hv <;> rcases cc with hc | hc | hc <;>
    norm_num [hv,hc,raw,I,base]

theorem local_row1 (v c : ℤ) (hv : 0≤v ∧ v≤2) (hc : 0≤c ∧ c≤1) :
    I (v=2) ≤ raw v 1 c := by
  have vv : v=0 ∨ v=1 ∨ v=2 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases vv with hv | hv | hv <;> rcases cc with hc | hc <;>
    norm_num [hv,hc,raw,I]

section
variable {n : ℕ}
public abbrev ix (n : ℕ) := Fin n
@[expose] public def cnt (s : ix n → ℤ) (x : ℤ) : ℤ := ∑ i, I (s i=x)
@[expose] public def rz (A : ix n → ix n → ℤ) (i : ix n) : ℤ := ∑ j, I (A i j=0)
@[expose] public def cz (A : ix n → ix n → ℤ) (j : ix n) : ℤ := ∑ i, I (A i j=0)
@[expose] public def rpay (A : ix n → ix n → ℤ) (r : ix n → ℤ) (i : ix n) : ℤ :=
  if r i=1 then w (rz A i) else 0
@[expose] public def cpay (A : ix n → ix n → ℤ) (c : ix n → ℤ) (j : ix n) : ℤ :=
  if c j=0 then 3*k (cz A j) else if c j=1 then w (cz A j) else 0
@[expose] public def score (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : ℤ :=
  (∑ i, ∑ j, raw (A i j) (r i) (c j)) + (∑ i, rpay A r i) + ∑ j, cpay A c j

public theorem rz_nn (A : ix n → ix n → ℤ) (i : ix n) : 0≤rz A i :=
  sum_nonneg (fun j _ => (ind_bounds (A i j=0)).1)
public theorem cz_nn (A : ix n → ix n → ℤ) (j : ix n) : 0≤cz A j :=
  sum_nonneg (fun i _ => (ind_bounds (A i j=0)).1)
theorem rpay_nn (A : ix n → ix n → ℤ) (r : ix n → ℤ) (i : ix n) : 0≤rpay A r i := by
  unfold rpay
  split
  · exact (k_w _ (rz_nn A i)).2.2.1
  · omega
theorem cpay_nn (A : ix n → ix n → ℤ) (c : ix n → ℤ) (j : ix n) : 0≤cpay A c j := by
  unfold cpay
  split
  · exact (k_w _ (cz_nn A j)).1
  split
  · exact (k_w _ (cz_nn A j)).2.2.1
  · omega

public theorem cnt_nn (s : ix n → ℤ) (x : ℤ) : 0≤cnt s x :=
  sum_nonneg (fun i _ => (ind_bounds (s i=x)).1)
public theorem cnt_sum (s : ix n → ℤ) (hs : ∀ i, 0≤s i ∧ s i≤2) :
    cnt s 0+cnt s 1+cnt s 2=(n:ℤ) := by
  unfold cnt
  rw [←sum_add_distrib,←sum_add_distrib]
  calc
    _ = ∑ _i : ix n, (1:ℤ) := by
      apply sum_congr rfl
      intro i _
      have h : s i=0 ∨ s i=1 ∨ s i=2 := by have := hs i; omega
      rcases h with h | h | h <;> norm_num [I,h]
    _ = _ := by simp

public theorem cnt_zero (s : ix n → ℤ) (x : ℤ) (hz : cnt s x=0) (i : ix n) : s i≠x := by
  intro h
  have hh : I (s i=x) ≤ cnt s x :=
    single_le_sum (fun j _ => (ind_bounds (s j=x)).1) (mem_univ i)
  simp [I,h,hz] at hh

-- The entire two-rectangle charge, over arbitrary size matrices, not a sample or scalar assumption.
public theorem rectangle_charge (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, 0≤c j ∧ c j≤2) :
    cnt r 0*cnt c 0 + cnt r 1*cnt c 1 - cnt c 0 ≤ score A r c ∧
    (cnt r 0=0 → cnt r 1*cnt c 1 ≤ score A r c) := by
  let Z00 : ℤ := ∑ i, ∑ j, I (A i j=0 ∧ r i=0 ∧ c j=0)
  let Z11 : ℤ := ∑ i, ∑ j, I (A i j=0 ∧ r i=1 ∧ c j=1)
  let Raw : ℤ := ∑ i, ∑ j, raw (A i j) (r i) (c j)
  let R : ℤ := ∑ i, rpay A r i
  let C0 : ℤ := ∑ j, if c j=0 then 3*k (cz A j) else 0
  let C1 : ℤ := ∑ j, if c j=1 then w (cz A j) else 0
  have hscore : score A r c = Raw+R+C0+C1 := by
    unfold score Raw R C0 C1
    have he : (∑ j, cpay A c j) = (∑ j, ((if c j=0 then 3*k (cz A j) else 0) + (if c j=1 then w (cz A j) else 0))) := by
      apply sum_congr rfl
      intro j _
      by_cases h0 : c j=0 <;> by_cases h1 : c j=1 <;> simp_all [cpay]
    rw [he,sum_add_distrib]
    omega
  have hrect : cnt r 0*cnt c 0 + cnt r 1*cnt c 1 ≤ Raw+Z00+Z11 := by
    unfold cnt Raw Z00 Z11
    rw [sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun j _ => local_rectangle _ _ _ (hA i j) (hr i) (hc j))
  have h0 : Z00 ≤ C0+cnt c 0 := by
    unfold Z00 C0 cnt
    rw [sum_comm,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hj : c j=0
    · have hz : (∑ i, I (A i j=0 ∧ r i=0 ∧ c j=0)) ≤ cz A j := by
        unfold cz
        apply sum_le_sum
        intro i _
        by_cases h : A i j=0 <;> by_cases hh : r i=0 <;> simp [I,h,hh,hj]
      have hk := (k_w _ (cz_nn A j)).2.1
      rw [if_pos hj]
      have hi : I (c j=0)=1 := by simp [I,hj]
      rw [hi]
      omega
    · simp [I,hj]
  have h1r : Z11 ≤ 2*R := by
    unfold Z11 R
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : r i=1
    · have hz : (∑ j, I (A i j=0 ∧ r i=1 ∧ c j=1)) ≤ rz A i := by
        unfold rz
        apply sum_le_sum
        intro j _
        by_cases h : A i j=0 <;> by_cases hh : c j=1 <;> simp [I,h,hh,hi]
      have hk := (k_w _ (rz_nn A i)).2.2.2.1
      unfold rpay
      rw [if_pos hi]
      omega
    · simp [rpay,I,hi]
  have h1c : Z11 ≤ 2*C1 := by
    unfold Z11 C1
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j _
    by_cases hj : c j=1
    · have hz : (∑ i, I (A i j=0 ∧ r i=1 ∧ c j=1)) ≤ cz A j := by
        unfold cz
        apply sum_le_sum
        intro i _
        by_cases h : A i j=0 <;> by_cases hh : r i=1 <;> simp [I,h,hh,hj]
      have hk := (k_w _ (cz_nn A j)).2.2.2.1
      rw [if_pos hj]
      omega
    · simp [I,hj]
  refine ⟨by omega, ?_⟩
  intro ha
  have hz : Z00=0 := by
    unfold Z00
    simp [I, fun i => cnt_zero r 0 ha i]
  have hcn : 0≤C0 := by
    unfold C0
    apply sum_nonneg
    intro j _
    split
    · exact (k_w _ (cz_nn A j)).1
    · omega
  rw [ha,zero_mul,zero_add] at hrect
  omega

-- Independent extra bound for the exceptional nearly-full status0 rectangles.
theorem row_charge (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hc : ∀ j, 0≤c j ∧ c j≤2) (hr2 : cnt c 2=0)
    (hb : ∀ i, 3≤∑ j, base (A i j))
    (hn : ∀ i, 1≤rz A i + ∑ j, I (A i j=2)) :
    (3-2*((n:ℤ)-cnt c 0))*cnt r 0 + cnt r 1 ≤ score A r c := by
  have hnon0 : (∑ j : ix n, I (c j≠0)) = (n:ℤ)-cnt c 0 := by
    have he : (∑ j : ix n, (I (c j≠0)+I (c j=0))) = (n:ℤ) := by
      calc
        _ = ∑ _j : ix n, (1:ℤ) := by
          apply sum_congr rfl
          intro j _
          by_cases h : c j=0 <;> simp [I,h]
        _ = _ := by simp
    rw [sum_add_distrib] at he
    unfold cnt
    omega
  have hrows : ∀ i, (3-2*((n:ℤ)-cnt c 0))*I (r i=0)+I (r i=1) ≤
      (∑ j, raw (A i j) (r i) (c j))+rpay A r i := by
    intro i
    have hnraw : 0≤∑ j, raw (A i j) (r i) (c j) :=
      sum_nonneg (fun j _ => raw_nn _ _ _)
    have hpay := rpay_nn A r i
    by_cases h0 : r i=0
    · have hh := sum_le_sum (s:=univ) (fun j (_ : j∈univ) => local_row0 (A i j) (c j) (hA i j) (hc j))
      rw [sum_sub_distrib,←mul_sum,hnon0] at hh
      have hbase := hb i
      simp [I,h0,rpay] 
      omega
    by_cases h1 : r i=1
    · have hcs : ∀ j, 0≤c j ∧ c j≤1 := by
        intro j
        have h := hc j
        have hne := cnt_zero c 2 hr2 j
        omega
      have hh := sum_le_sum (s:=univ) (fun j (_ : j∈univ) => local_row1 (A i j) (c j) (hA i j) (hcs j))
      have hh' : (∑ j, I (A i j=2)) ≤ ∑ j, raw (A i j) (r i) (c j) := by simpa only [h1] using hh
      have hN := hn i
      have hw := k_w _ (rz_nn A i)
      have hi0 : I (r i=0)=0 := by simp [I,h0]
      have hi1 : I (r i=1)=1 := by simp [I,h1]
      have hpay' : rpay A r i=w (rz A i) := by simp [rpay,h1]
      rw [hi0,hi1,hpay',mul_zero,zero_add]
      by_cases hz : rz A i=0
      · omega
      · have := rz_nn A i
        have hw1 := hw.2.2.2.2 (by omega)
        omega
    · simp [I,h0,h1]
      omega
  have hsum := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => hrows i)
  rw [sum_add_distrib,←mul_sum,sum_add_distrib] at hsum
  have hc0 : 0≤∑ j, cpay A c j := sum_nonneg (fun j _ => cpay_nn A c j)
  unfold cnt at hsum ⊢
  unfold score
  omega

public theorem classifier (n a b c p q r S : ℤ)
    (hn : 8≤n) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hp : 0≤p) (hq : 0≤q) (hr : 0≤r)
    (hrow : a+b+c=n) (hcol : p+q+r=n)
    (hrect : a*p+b*q-p≤S) (hzero : a=0 → b*q≤S)
    (hrowcharge : r=0 → (3-2*(n-p))*a+b≤S)
    (hmod : (S+n-2*(a+p)+c+r)%3=0)
    (hneg : S+n-2*(a+p)+c+r<0) :
    (a≤1 ∧ q=0) ∨ (p≤1 ∧ b=0) := by
  have hstrict : S+n-2*(a+p)+c+r≤ -3 := by omega
  by_cases ha2 : 2≤a
  · by_cases hp2 : 2≤p
    · exfalso
      by_cases hap : a≤p
      · have hcover : n-p≤b*q+c+r := by
          by_cases h0 : b=0
          · simp [h0]; omega
          have hm := mul_nonneg (show 0≤b-1 by omega) hq
          nlinarith
        have hbound : (a-4)*p+2*n-2*a ≤ S+n-2*(a+p)+c+r := by nlinarith
        by_cases h2 : a=2
        · subst a
          by_cases hsmall : p≤n-2
          · omega
          by_cases hfull : p=n
          · have hh := hrowcharge (by omega)
            rw [hfull] at hh
            simp at hh
            omega
          have hp1 : p=n-1 := by omega
          by_cases hq1 : q=1
          · have hh := hrowcharge (by omega)
            rw [hp1] at hh
            have he : 3-2*(n-(n-1))=1 := by omega
            rw [he,one_mul] at hh
            omega
          have hq0 : q=0 := by omega
          rw [hp1,hq0] at hrect
          simp at hrect
          omega
        by_cases h3 : a=3
        · subst a
          omega
        have hm := mul_nonneg (show 0≤a-4 by omega) hp
        nlinarith
      · have hcover : n-a≤b*q+c+r := by
          by_cases h0 : q=0
          · simp [h0]; omega
          have hm := mul_nonneg hb (show 0≤q-1 by omega)
          nlinarith
        have hbound : (p-3)*a+2*n-3*p≤S+n-2*(a+p)+c+r := by nlinarith
        by_cases h2 : p=2
        · subst p
          omega
        have hm := mul_nonneg (show 0≤p-3 by omega) (show 0≤a-p by omega)
        have hs := sq_nonneg (p-3)
        nlinarith
    · right
      refine ⟨by omega, ?_⟩
      by_contra h
      have hm := mul_nonneg (show 0≤b-1 by omega) hq
      have hcover : n-p≤b*q+c+r := by nlinarith
      have hbound : a*p-p+2*n-2*a-3*p ≤ S+n-2*(a+p)+c+r := by nlinarith
      have hcover2 : n-p≤q+r := by omega
      have hcover3 : n-p≤b*q+r := by nlinarith
      by_cases hp0 : p=0
      · subst p
        omega
      have hp1 : p=1 := by omega
      subst p
      omega
  · by_cases hq0 : q=0
    · exact Or.inl ⟨by omega,hq0⟩
    have hmul := mul_nonneg hb (show 0≤q-1 by omega)
    have hcover : n-a≤b*q+c := by nlinarith
    by_cases ha0 : a=0
    · have hh := hzero ha0
      omega
    have ha1 : a=1 := by omega
    subst a
    omega

theorem negative_cut_small (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hn : 8≤(n:ℤ))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, 0≤c j ∧ c j≤2)
    (hb : ∀ i, 3≤∑ j, base (A i j))
    (hno : ∀ i, 1≤rz A i+∑ j, I (A i j=2))
    (hm : (score A r c+(n:ℤ)-2*(cnt r 0+cnt c 0)+cnt r 2+cnt c 2)%3=0)
    (hneg : score A r c+(n:ℤ)-2*(cnt r 0+cnt c 0)+cnt r 2+cnt c 2<0) :
    (cnt r 0≤1 ∧ cnt c 1=0) ∨ (cnt c 0≤1 ∧ cnt r 1=0) := by
  have hrect := rectangle_charge A r c hA hr hc
  exact classifier (n:ℤ) (cnt r 0) (cnt r 1) (cnt r 2) (cnt c 0) (cnt c 1) (cnt c 2) (score A r c)
    hn (cnt_nn r 0) (cnt_nn r 1) (cnt_nn r 2) (cnt_nn c 0) (cnt_nn c 1) (cnt_nn c 2)
    (cnt_sum r hr) (cnt_sum c hc) hrect.1 hrect.2 (fun h => row_charge A r c hA hc h hb hno) hm hneg

end
end MyersonSupportReserveCut

namespace MyersonSupportReserveCut
section
variable {n : ℕ}

@[expose] public def line1 (v : ℤ) : ℤ := if v=0 then 2 else if v=2 then 1 else 0
@[expose] public def cross (v r c : ℤ) : ℤ :=
  I ((v=1 ∧ 1≤r ∧ 1≤c) ∨ (v=2 ∧ r=2 ∧ c=2))

theorem cell_budget (v : ℤ) (hv : 0≤v ∧ v≤2) :
    base v+v=3*I (v≠0) ∧ base v+line1 v=2 ∧
    v=1-I (v=0)+I (v=2) := by
  have h : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases h with h | h | h <;> norm_num [h,base,line1,I]

theorem cell_normalization (v r c : ℤ) (hv : 0≤v ∧ v≤2)
    (hr : 0≤r ∧ r≤2) (hc : 0≤c ∧ c≤2) :
    I (r=0)*base v+I (r=1)*line1 v+
    I (c=0)*base v+I (c=1)*line1 v-base v+3*cross v r c =
    raw v r c+2*I (v=0)*I (r=1)+2*I (v=0)*I (c=1) := by
  have vv : v=0 ∨ v=1 ∨ v=2 := by omega
  have rr : r=0 ∨ r=1 ∨ r=2 := by omega
  have cc : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases vv with hv | hv | hv <;> rcases rr with hr | hr | hr <;>
    rcases cc with hc | hc | hc <;> norm_num [hv,hr,hc,raw,I,base,line1,cross]

@[expose] public def t (v : ix n → ℤ) : ℤ := ((∑ j, base (v j))-3)/3
@[expose] public def zcount (v : ix n → ℤ) : ℤ := ∑ j, I (v j=0)
def capR (m : ℤ) (v : ix n → ℤ) (s : ℤ) : ℤ :=
  I (s=0)*t v+I (s=1)*(2*m-t v-k (zcount v))
def capC (m : ℤ) (v : ix n → ℤ) (s : ℤ) : ℤ :=
  I (s=0)*(t v+k (zcount v))+I (s=1)*(2*m-t v-k (zcount v))

theorem line_budget (v : ix n → ℤ) (m : ℤ) (hn : (n:ℤ)=3*m+2)
    (hv : ∀ j, 0≤v j ∧ v j≤2) (hs : (∑ j, v j)%3=0)
    (hnz : ∃ j, v j≠0) :
    3*t v=(∑ j, base (v j))-3 ∧
    3*(2*m-t v)=(∑ j, line1 (v j))-1 ∧
    3≤∑ j, base (v j) ∧ 1≤zcount v+∑ j, I (v j=2) := by
  have h1 : (∑ j, base (v j))+(∑ j, v j)=3*∑ j, I (v j≠0) := by
    rw [←sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun j _ => (cell_budget _ (hv j)).1)
  have h2 : (∑ j, base (v j))+(∑ j, line1 (v j))=2*(n:ℤ) := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _j : ix n, (2:ℤ) := sum_congr rfl (fun j _ => (cell_budget _ (hv j)).2.1)
      _ = _ := by simp; ring
  have h3 : (∑ j, v j)=(n:ℤ)-zcount v+∑ j, I (v j=2) := by
    calc
      _ = ∑ j, (1-I (v j=0)+I (v j=2)) := sum_congr rfl (fun j _ => (cell_budget _ (hv j)).2.2)
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib]; simp [zcount]
  obtain ⟨j,hj⟩ := hnz
  have hnn : ∀ i, 0≤base (v i) := by
    intro i
    unfold base
    split <;> (try split) <;> omega
  have hpos : 1≤base (v j) := by
    have := hv j
    unfold base
    split <;> (try split) <;> omega
  have hb : 1≤∑ j, base (v j) := hpos.trans (single_le_sum (fun i _ => hnn i) (mem_univ j))
  have hz : 0≤zcount v := sum_nonneg (fun i _ => (ind_bounds (v i=0)).1)
  have ht : 0≤∑ j, I (v j=2) := sum_nonneg (fun i _ => (ind_bounds (v i=2)).1)
  unfold t
  omega

theorem line_capR_identity (v : ix n → ℤ) (m s : ℤ) (hn : (n:ℤ)=3*m+2)
    (hv : ∀ j, 0≤v j ∧ v j≤2) (hs : (∑ j, v j)%3=0) (hnz : ∃ j, v j≠0) :
    3*capR m v s =
    (∑ j, (I (s=0)*base (v j)+I (s=1)*line1 (v j)))-
    3*I (s=0)-I (s=1)-I (s=1)*(3*k (zcount v)) := by
  have h := line_budget v m hn hv hs hnz
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  unfold capR
  calc
    _ = I (s=0)*(3*t v)+I (s=1)*(3*(2*m-t v)-3*k (zcount v)) := by ring
    _ = _ := by rw [h.1,h.2.1]; ring

theorem line_capC_identity (v : ix n → ℤ) (m s : ℤ) (hn : (n:ℤ)=3*m+2)
    (hv : ∀ j, 0≤v j ∧ v j≤2) (hs : (∑ j, v j)%3=0) (hnz : ∃ j, v j≠0) :
    3*capC m v s =
    (∑ j, (I (s=0)*base (v j)+I (s=1)*line1 (v j)))-
    3*I (s=0)-I (s=1)+(I (s=0)-I (s=1))*(3*k (zcount v)) := by
  have h := line_budget v m hn hv hs hnz
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  unfold capC
  calc
    _ = I (s=0)*(3*t v+3*k (zcount v))+I (s=1)*(3*(2*m-t v)-3*k (zcount v)) := by ring
    _ = _ := by rw [h.1,h.2.1]; ring

theorem actual_cut_identity (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m+2)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, 0≤c j ∧ c j≤2)
    (hR : ∀ i, (∑ j, A i j)%3=0) (hC : ∀ j, (∑ i, A i j)%3=0)
    (hRn : ∀ i, ∃ j, A i j≠0) (hCn : ∀ j, ∃ i, A i j≠0) :
    3*((∑ i, capR m (A i) (r i))+(∑ j, capC m (fun i => A i j) (c j))+
       (∑ i, ∑ j, cross (A i j) (r i) (c j))-(∑ i, t (A i))) =
    score A r c+(n:ℤ)-2*(cnt r 0+cnt c 0)+cnt r 2+cnt c 2 := by
  let BR : ℤ := ∑ i, ∑ j, (I (r i=0)*base (A i j)+I (r i=1)*line1 (A i j))
  let BC : ℤ := ∑ i, ∑ j, (I (c j=0)*base (A i j)+I (c j=1)*line1 (A i j))
  let KR : ℤ := ∑ i, I (r i=1)*(3*k (rz A i))
  let KC : ℤ := ∑ j, (I (c j=0)-I (c j=1))*(3*k (cz A j))
  let B0 : ℤ := ∑ i, ∑ j, base (A i j)
  let X : ℤ := ∑ i, ∑ j, cross (A i j) (r i) (c j)
  let ZR : ℤ := ∑ i, I (r i=1)*(2*rz A i)
  let ZC : ℤ := ∑ j, I (c j=1)*(2*cz A j)
  let Raw : ℤ := ∑ i, ∑ j, raw (A i j) (r i) (c j)
  have hrr : 3*(∑ i, capR m (A i) (r i))=BR-3*cnt r 0-cnt r 1-KR := by
    unfold BR KR cnt
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
    exact sum_congr rfl (fun i _ => line_capR_identity (A i) m (r i) hn (hA i) (hR i) (hRn i))
  have hcc : 3*(∑ j, capC m (fun i => A i j) (c j))=BC-3*cnt c 0-cnt c 1+KC := by
    unfold BC KC cnt
    rw [sum_comm (s:=univ),mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun j _ => line_capC_identity (fun i => A i j) m (c j) hn (fun i => hA i j) (hC j) (hCn j))
  have ht : 3*(∑ i, t (A i))=B0-3*(n:ℤ) := by
    unfold B0
    rw [mul_sum]
    calc
      _ = ∑ i, ((∑ j, base (A i j))-3) := sum_congr rfl (fun i _ => (line_budget (A i) m hn (hA i) (hR i) (hRn i)).1)
      _ = _ := by rw [sum_sub_distrib]; simp; ring
  have hzr : ZR=∑ i, ∑ j, 2*I (A i j=0)*I (r i=1) := by
    unfold ZR rz
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hzc : ZC=∑ i, ∑ j, 2*I (A i j=0)*I (c j=1) := by
    unfold ZC cz
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hnorm : BR+BC-B0+3*X=Raw+ZR+ZC := by
    rw [hzr,hzc]
    unfold B0 X Raw BR BC
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    linarith [cell_normalization (A i j) (r i) (c j) (hA i j) (hr i) (hc j)]
  have hscore : score A r c=Raw+ZR+ZC-KR+KC := by
    unfold score ZR ZC KR KC Raw
    have hrow : (∑ i, rpay A r i)=(∑ i, (I (r i=1)*(2*rz A i)-I (r i=1)*(3*k (rz A i)))) := by
      apply sum_congr rfl
      intro i _
      by_cases h : r i=1 <;> simp [I,rpay,w,h]
    have hcol : (∑ j, cpay A c j)=(∑ j, (I (c j=1)*(2*cz A j)+(I (c j=0)-I (c j=1))*(3*k (cz A j)))) := by
      apply sum_congr rfl
      intro j _
      by_cases h0 : c j=0 <;> by_cases h1 : c j=1 <;> simp_all [I,cpay,w] <;> ring
    rw [hrow,hcol,sum_sub_distrib,sum_add_distrib]
    ring
  have hrt := cnt_sum r hr
  have hct := cnt_sum c hc
  change 3*((∑ i, capR m (A i) (r i))+(∑ j, capC m (fun i => A i j) (c j))+X-(∑ i, t (A i)))=_
  linarith

theorem actual_negative_cut_small (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m+2) (hsize : 8≤(n:ℤ))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, 0≤c j ∧ c j≤2)
    (hR : ∀ i, (∑ j, A i j)%3=0) (hC : ∀ j, (∑ i, A i j)%3=0)
    (hRn : ∀ i, ∃ j, A i j≠0) (hCn : ∀ j, ∃ i, A i j≠0)
    (hneg : (∑ i, capR m (A i) (r i))+(∑ j, capC m (fun i => A i j) (c j))+
       (∑ i, ∑ j, cross (A i j) (r i) (c j))<(∑ i, t (A i))) :
    (cnt r 0≤1 ∧ cnt c 1=0) ∨ (cnt c 0≤1 ∧ cnt r 1=0) := by
  have h := actual_cut_identity A r c m hn hA hr hc hR hC hRn hCn
  apply negative_cut_small A r c hsize hA hr hc
  · intro i
    exact (line_budget (A i) m hn (hA i) (hR i) (hRn i)).2.2.1
  · intro i
    exact (line_budget (A i) m hn (hA i) (hR i) (hRn i)).2.2.2
  · omega
  · omega

end
end MyersonSupportReserveCut

namespace MyersonSupportReserveCut
section
variable {n : ℕ}

@[expose] public def tA (v : ix n → ℤ) : ℤ := ((∑ j, base (v j))-2)/3
@[expose] public def capRA (m : ℤ) (v : ix n → ℤ) (s : ℤ) : ℤ :=
  I (s=0)*tA v+I (s=1)*(2*m-1-tA v-k (zcount v))
@[expose] public def capCA (m : ℤ) (v : ix n → ℤ) (s : ℤ) : ℤ :=
  I (s=0)*(tA v+k (zcount v))+I (s=1)*(2*m-1-tA v-k (zcount v))

public theorem line_budgetA (v : ix n → ℤ) (m : ℤ) (hn : (n:ℤ)=3*m)
    (hv : ∀ j, 0≤v j ∧ v j≤2) (hs : (∑ j, v j)%3=1)
    (hnz : ∃ j, v j≠0) :
    3*tA v=(∑ j, base (v j))-2 ∧
    3*(2*m-1-tA v)=(∑ j, line1 (v j))-1 ∧
    2≤∑ j, base (v j) ∧ 1≤zcount v+∑ j, I (v j=2) := by
  have h1 : (∑ j, base (v j))+(∑ j, v j)=3*∑ j, I (v j≠0) := by
    rw [←sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun j _ => (cell_budget _ (hv j)).1)
  have h2 : (∑ j, base (v j))+(∑ j, line1 (v j))=2*(n:ℤ) := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _j : ix n, (2:ℤ) := sum_congr rfl (fun j _ => (cell_budget _ (hv j)).2.1)
      _ = _ := by simp; ring
  have h3 : (∑ j, v j)=(n:ℤ)-zcount v+∑ j, I (v j=2) := by
    calc
      _ = ∑ j, (1-I (v j=0)+I (v j=2)) := sum_congr rfl (fun j _ => (cell_budget _ (hv j)).2.2)
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib]; simp [zcount]
  obtain ⟨j,hj⟩ := hnz
  have hnn : ∀ i, 0≤base (v i) := by
    intro i
    unfold base
    split <;> (try split) <;> omega
  have hpos : 1≤base (v j) := by
    have := hv j
    unfold base
    split <;> (try split) <;> omega
  have hb : 1≤∑ j, base (v j) := hpos.trans (single_le_sum (fun i _ => hnn i) (mem_univ j))
  have hz : 0≤zcount v := sum_nonneg (fun i _ => (ind_bounds (v i=0)).1)
  have ht : 0≤∑ j, I (v j=2) := sum_nonneg (fun i _ => (ind_bounds (v i=2)).1)
  unfold tA
  omega

theorem line_capR_identityA (v : ix n → ℤ) (m s : ℤ) (hn : (n:ℤ)=3*m)
    (hv : ∀ j, 0≤v j ∧ v j≤2) (hs : (∑ j, v j)%3=1) (hnz : ∃ j, v j≠0) :
    3*capRA m v s =
    (∑ j, (I (s=0)*base (v j)+I (s=1)*line1 (v j)))-
    2*I (s=0)-I (s=1)-I (s=1)*(3*k (zcount v)) := by
  have h := line_budgetA v m hn hv hs hnz
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  unfold capRA
  calc
    _ = I (s=0)*(3*tA v)+I (s=1)*(3*(2*m-1-tA v)-3*k (zcount v)) := by ring
    _ = _ := by rw [h.1,h.2.1]; ring

theorem line_capC_identityA (v : ix n → ℤ) (m s : ℤ) (hn : (n:ℤ)=3*m)
    (hv : ∀ j, 0≤v j ∧ v j≤2) (hs : (∑ j, v j)%3=1) (hnz : ∃ j, v j≠0) :
    3*capCA m v s =
    (∑ j, (I (s=0)*base (v j)+I (s=1)*line1 (v j)))-
    2*I (s=0)-I (s=1)+(I (s=0)-I (s=1))*(3*k (zcount v)) := by
  have h := line_budgetA v m hn hv hs hnz
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  unfold capCA
  calc
    _ = I (s=0)*(3*tA v+3*k (zcount v))+I (s=1)*(3*(2*m-1-tA v)-3*k (zcount v)) := by ring
    _ = _ := by rw [h.1,h.2.1]; ring

public theorem actual_cut_identityA (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, 0≤c j ∧ c j≤2)
    (hR : ∀ i, (∑ j, A i j)%3=1) (hC : ∀ j, (∑ i, A i j)%3=1)
    (hRn : ∀ i, ∃ j, A i j≠0) (hCn : ∀ j, ∃ i, A i j≠0) :
    3*((∑ i, capRA m (A i) (r i))+(∑ j, capCA m (fun i => A i j) (c j))+
       (∑ i, ∑ j, cross (A i j) (r i) (c j))-(∑ i, tA (A i))) =
    score A r c-(cnt r 0+cnt c 0)+cnt r 2+cnt c 2 := by
  let BR : ℤ := ∑ i, ∑ j, (I (r i=0)*base (A i j)+I (r i=1)*line1 (A i j))
  let BC : ℤ := ∑ i, ∑ j, (I (c j=0)*base (A i j)+I (c j=1)*line1 (A i j))
  let KR : ℤ := ∑ i, I (r i=1)*(3*k (rz A i))
  let KC : ℤ := ∑ j, (I (c j=0)-I (c j=1))*(3*k (cz A j))
  let B0 : ℤ := ∑ i, ∑ j, base (A i j)
  let X : ℤ := ∑ i, ∑ j, cross (A i j) (r i) (c j)
  let ZR : ℤ := ∑ i, I (r i=1)*(2*rz A i)
  let ZC : ℤ := ∑ j, I (c j=1)*(2*cz A j)
  let Raw : ℤ := ∑ i, ∑ j, raw (A i j) (r i) (c j)
  have hrr : 3*(∑ i, capRA m (A i) (r i))=BR-2*cnt r 0-cnt r 1-KR := by
    unfold BR KR cnt
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
    exact sum_congr rfl (fun i _ => line_capR_identityA (A i) m (r i) hn (hA i) (hR i) (hRn i))
  have hcc : 3*(∑ j, capCA m (fun i => A i j) (c j))=BC-2*cnt c 0-cnt c 1+KC := by
    unfold BC KC cnt
    rw [sum_comm (s:=univ),mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun j _ => line_capC_identityA (fun i => A i j) m (c j) hn (fun i => hA i j) (hC j) (hCn j))
  have ht : 3*(∑ i, tA (A i))=B0-2*(n:ℤ) := by
    unfold B0
    rw [mul_sum]
    calc
      _ = ∑ i, ((∑ j, base (A i j))-2) := sum_congr rfl (fun i _ => (line_budgetA (A i) m hn (hA i) (hR i) (hRn i)).1)
      _ = _ := by rw [sum_sub_distrib]; simp; ring
  have hzr : ZR=∑ i, ∑ j, 2*I (A i j=0)*I (r i=1) := by
    unfold ZR rz
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hzc : ZC=∑ i, ∑ j, 2*I (A i j=0)*I (c j=1) := by
    unfold ZC cz
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hnorm : BR+BC-B0+3*X=Raw+ZR+ZC := by
    rw [hzr,hzc]
    unfold B0 X Raw BR BC
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    linarith [cell_normalization (A i j) (r i) (c j) (hA i j) (hr i) (hc j)]
  have hscore : score A r c=Raw+ZR+ZC-KR+KC := by
    unfold score ZR ZC KR KC Raw
    have hrow : (∑ i, rpay A r i)=(∑ i, (I (r i=1)*(2*rz A i)-I (r i=1)*(3*k (rz A i)))) := by
      apply sum_congr rfl
      intro i _
      by_cases h : r i=1 <;> simp [I,rpay,w,h]
    have hcol : (∑ j, cpay A c j)=(∑ j, (I (c j=1)*(2*cz A j)+(I (c j=0)-I (c j=1))*(3*k (cz A j)))) := by
      apply sum_congr rfl
      intro j _
      by_cases h0 : c j=0 <;> by_cases h1 : c j=1 <;> simp_all [I,cpay,w] <;> ring
    rw [hrow,hcol,sum_sub_distrib,sum_add_distrib]
    ring
  have hrt := cnt_sum r hr
  have hct := cnt_sum c hc
  change 3*((∑ i, capRA m (A i) (r i))+(∑ j, capCA m (fun i => A i j) (c j))+X-(∑ i, tA (A i)))=_
  linarith

theorem classifierA (n a b c p q r S : ℤ)
    (hn : 12≤n) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hp : 0≤p) (hq : 0≤q) (hr : 0≤r)
    (hrow : a+b+c=n) (hcol : p+q+r=n)
    (hrect : a*p+b*q-p≤S) (hzero : a=0 → b*q≤S)
    (hmod : (S+c+r-a-p)%3=0) (hneg : S+c+r-a-p<0) :
    (a≤1 ∧ q=0) ∨ (p≤1 ∧ b=0) := by
  have hstrict : S+c+r-a-p≤ -3 := by omega
  by_cases ha2 : 2≤a
  · by_cases hp2 : 2≤p
    · exfalso
      by_cases hap : a≤p
      · have hcover : n-p≤b*q+c+r := by
          by_cases h0 : b=0
          · simp [h0]; omega
          have hm := mul_nonneg (show 0≤b-1 by omega) hq
          nlinarith
        have hbound : (a-3)*p+n-a≤S+c+r-a-p := by nlinarith
        by_cases h2 : a=2
        · subst a; omega
        have hm := mul_nonneg (show 0≤a-3 by omega) hp
        nlinarith
      · have hcover : n-a≤b*q+c+r := by
          by_cases h0 : q=0
          · simp [h0]; omega
          have hm := mul_nonneg hb (show 0≤q-1 by omega)
          nlinarith
        have hbound : (p-2)*a+n-2*p≤S+c+r-a-p := by nlinarith
        by_cases h2 : p=2
        · subst p; omega
        have hm := mul_nonneg (show 0≤p-2 by omega) (show 0≤a-p by omega)
        have hs := sq_nonneg (p-2)
        nlinarith
    · right
      refine ⟨by omega, ?_⟩
      by_contra h
      have hm := mul_nonneg (show 0≤b-1 by omega) hq
      by_cases hp0 : p=0
      · subst p
        nlinarith
      have hp1 : p=1 := by omega
      subst p
      nlinarith
  · by_cases hq0 : q=0
    · exact Or.inl ⟨by omega,hq0⟩
    have hm := mul_nonneg hb (show 0≤q-1 by omega)
    by_cases ha0 : a=0
    · have hh := hzero ha0
      nlinarith
    have ha1 : a=1 := by omega
    subst a
    nlinarith

public theorem actual_negative_cut_smallA (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m) (hsize : 12≤(n:ℤ))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, 0≤c j ∧ c j≤2)
    (hR : ∀ i, (∑ j, A i j)%3=1) (hC : ∀ j, (∑ i, A i j)%3=1)
    (hRn : ∀ i, ∃ j, A i j≠0) (hCn : ∀ j, ∃ i, A i j≠0)
    (hneg : (∑ i, capRA m (A i) (r i))+(∑ j, capCA m (fun i => A i j) (c j))+
       (∑ i, ∑ j, cross (A i j) (r i) (c j))<(∑ i, tA (A i))) :
    (cnt r 0≤1 ∧ cnt c 1=0) ∨ (cnt c 0≤1 ∧ cnt r 1=0) := by
  have h := actual_cut_identityA A r c m hn hA hr hc hR hC hRn hCn
  have hh := rectangle_charge A r c hA hr hc
  apply classifierA (n:ℤ) (cnt r 0) (cnt r 1) (cnt r 2) (cnt c 0) (cnt c 1) (cnt c 2) (score A r c)
    hsize (cnt_nn r 0) (cnt_nn r 1) (cnt_nn r 2) (cnt_nn c 0) (cnt_nn c 1) (cnt_nn c 2)
    (cnt_sum r hr) (cnt_sum c hc) hh.1 hh.2
  · omega
  · omega

end
end MyersonSupportReserveCut

namespace MyersonSupportReserveCut
section WeakWitness
variable {n : ℕ}

-- One weak witness, with the small axis already oriented as rows.
@[expose] public def defect (v c : ix n → ℤ) : ℤ :=
  min ((∑ j, raw (v j) 1 (c j))+w (zcount v))
      ((∑ j, raw (v j) 2 (c j))+1)

@[expose] public def outsideMass (v c : ix n → ℤ) : ℤ := ∑ j, I (c j=0)*base (v j)
@[expose] public def outsideZeros (v c : ix n → ℤ) : ℤ := ∑ j, I (c j=0 ∧ v j=0)
@[expose] public def G (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : ℤ :=
  ∑ i, I (r i≠0)*defect (A i) c
@[expose] public def E (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : ℤ :=
  ∑ i, I (r i=0)*outsideMass (A i) c
@[expose] public def Z (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : ℤ :=
  ∑ i, I (r i=0)*outsideZeros (A i) c
@[expose] public def penalty (A : ix n → ix n → ℤ) (r : ix n → ℤ) : ℤ :=
  ∑ i, I (r i=0)*(3*k (rz A i))
@[expose] public def trans (A : ix n → ix n → ℤ) : ix n → ix n → ℤ := fun j i => A i j

public theorem raw_sym (v r c : ℤ) : raw v r c=raw v c r := by
  unfold raw
  by_cases h0 : v=0
  · simp [h0]
  by_cases h1 : v=1
  · simp [h0,h1,and_comm]
  · simp [h0,h1,and_comm]

theorem raw0_small (v s : ℤ) (hv : 0≤v ∧ v≤2) (hs : s=0 ∨ s=2) :
    raw v 0 s=I (s=0)*base v := by
  have hh : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases hh with hv | hv | hv <;> rcases hs with hs | hs <;>
    norm_num [raw,I,base,hv,hs]

public theorem defect_nonneg (v c : ix n → ℤ) : 0≤defect v c := by
  have h1 : 0≤∑ j, raw (v j) 1 (c j) := sum_nonneg (fun j _ => raw_nn _ _ _)
  have h2 : 0≤∑ j, raw (v j) 2 (c j) := sum_nonneg (fun j _ => raw_nn _ _ _)
  have hz : 0≤zcount v := sum_nonneg (fun j _ => (ind_bounds (v j=0)).1)
  have hw := (k_w _ hz).2.2.1
  unfold defect
  omega

public theorem row_weak_charge (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, c j=0 ∨ c j=2) :
    G A r c+E A r c ≤ (∑ i, ∑ j, raw (A i j) (r i) (c j))+
         (∑ i, rpay A r i)+cnt r 2 := by
  have hh : ∀ i, I (r i≠0)*defect (A i) c+I (r i=0)*outsideMass (A i) c
      ≤ (∑ j, raw (A i j) (r i) (c j))+rpay A r i+I (r i=2) := by
    intro i
    have hi : r i=0 ∨ r i=1 ∨ r i=2 := by have := hr i; omega
    rcases hi with h | h | h
    · have he : (∑ j, raw (A i j) 0 (c j))=outsideMass (A i) c :=
        sum_congr rfl (fun j _ => raw0_small _ _ (hA i j) (hc j))
      simp [I,h,rpay,he]
    · simp [I,h,rpay,defect,zcount,rz]
    · simp [I,h,rpay,defect]
  have hs := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => hh i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at hs
  exact hs

theorem forward_weak_charge (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, c j=0 ∨ c j=2) :
    G A r c+E A r c ≤ score A r c+cnt r 2 := by
  have hh := row_weak_charge A r c hA hr hc
  have hp : 0≤∑ j, cpay A c j := sum_nonneg (fun j _ => cpay_nn A c j)
  unfold score
  omega

public theorem backward_weak_charge (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, c j=0 ∨ c j=2) :
    G A r c+E A r c+penalty A r ≤ score (trans A) c r+cnt r 2 := by
  have hh := row_weak_charge A r c hA hr hc
  have hraw : (∑ j, ∑ i, raw (trans A j i) (c j) (r i))=
      (∑ i, ∑ j, raw (A i j) (r i) (c j)) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact raw_sym _ _ _
  have hcp : (∑ i, cpay (trans A) r i) = (∑ i, rpay A r i)+penalty A r := by
    unfold penalty
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hz : cz (trans A) i=rz A i := rfl
    unfold cpay rpay
    rw [hz]
    by_cases h0 : r i=0 <;> by_cases h1 : r i=1 <;> simp_all [I]
  have hnn : 0≤∑ j, rpay (trans A) c j := sum_nonneg (fun j _ => rpay_nn _ _ _)
  unfold score
  rw [hraw,hcp]
  omega

theorem local_mass_bound (v s : ℤ) (hv : 0≤v ∧ v≤2) :
    I (s=0)-I (s=0 ∧ v=0) ≤ I (s=0)*base v := by
  have hh : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases hh with hv | hv | hv <;> by_cases hs : s=0 <;>
    norm_num [I,base,hv,hs]

theorem row_mass_bound (v c : ix n → ℤ) (hv : ∀ j, 0≤v j ∧ v j≤2) :
    cnt c 0-outsideZeros v c ≤ outsideMass v c := by
  unfold cnt outsideZeros outsideMass
  rw [←sum_sub_distrib]
  exact sum_le_sum (fun j _ => local_mass_bound _ _ (hv j))

theorem row_zero_bound (v c : ix n → ℤ) :
    0≤outsideZeros v c ∧ outsideZeros v c≤cnt c 0 ∧ outsideZeros v c≤zcount v := by
  unfold outsideZeros cnt zcount
  refine ⟨sum_nonneg (fun j _ => (ind_bounds _).1),?_,?_⟩
  · apply sum_le_sum
    intro j _
    by_cases h : c j=0 <;> by_cases hv : v j=0 <;> simp [I,h,hv]
  · apply sum_le_sum
    intro j _
    by_cases h : c j=0 <;> by_cases hv : v j=0 <;> simp [I,h,hv]

public theorem total_mass_bound (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2) :
    cnt r 0*cnt c 0-Z A r c ≤ E A r c ∧
    Z A r c≤cnt r 0*cnt c 0 ∧
    cnt r 0*(cnt c 0-1) ≤ E A r c+penalty A r := by
  have h1 : (∑ i, I (r i=0)*(cnt c 0-outsideZeros (A i) c))≤E A r c := by
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (row_mass_bound (A i) c (hA i)) (ind_bounds _).1)
  have h2 : Z A r c≤∑ i, I (r i=0)*cnt c 0 := by
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (row_zero_bound (A i) c).2.1 (ind_bounds _).1)
  have h3 : (∑ i, I (r i=0)*(cnt c 0-1))≤∑ i, (I (r i=0)*outsideMass (A i) c+I (r i=0)*(3*k (rz A i))) := by
    apply sum_le_sum
    intro i _
    have hm := row_mass_bound (A i) c (hA i)
    have hz := (row_zero_bound (A i) c).2.2
    have hk := (k_w _ (rz_nn A i)).2.1
    change outsideZeros (A i) c≤rz A i at hz
    by_cases hi : r i=0 <;> simp [I,hi] <;> omega
  unfold Z at h1 h2
  simp_rw [mul_sub] at h1
  rw [sum_sub_distrib,←sum_mul] at h1
  rw [←sum_mul] at h2
  rw [←sum_mul,sum_add_distrib] at h3
  unfold cnt Z E penalty at *
  exact ⟨h1,h2,h3⟩

public theorem G_nonneg (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : 0≤G A r c :=
  sum_nonneg (fun i _ => mul_nonneg (ind_bounds _).1 (defect_nonneg _ _))

theorem small_forward_budget (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, c j=0 ∨ c j=2)
    (ha : cnt r 0≤1)
    (hneg : score A r c+(n:ℤ)-2*(cnt r 0+cnt c 0)+cnt r 2+cnt c 2≤ -3) :
    (cnt r 0=0 ∧ G A r c≤(n:ℤ)-3*cnt c 2-3) ∨
    (cnt r 0=1 ∧ G A r c≤Z A r c-2*cnt c 2-1 ∧ G A r c≤(n:ℤ)-3*cnt c 2-1) := by
  have hq : cnt c 1=0 := by
    unfold cnt
    apply sum_eq_zero
    intro j _
    rcases hc j with h | h <;> simp [I,h]
  have hc' : ∀ j, 0≤c j ∧ c j≤2 := by intro j; rcases hc j with h | h <;> omega
  have ht := cnt_sum c hc'
  have h := forward_weak_charge A r c hA hr hc
  have hm := total_mass_bound A r c hA
  have hann := cnt_nn r 0
  by_cases he : cnt r 0=0
  · left
    refine ⟨he,?_⟩
    rw [he,zero_mul] at hm
    omega
  · right
    have he1 : cnt r 0=1 := by omega
    rw [he1,one_mul] at hm
    exact ⟨he1,by omega,by omega⟩

theorem small_backward_budget (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, c j=0 ∨ c j=2)
    (ha : cnt r 0≤1) (hf : 1≤cnt c 2)
    (hneg : score (trans A) c r+(n:ℤ)-2*(cnt r 0+cnt c 0)+cnt r 2+cnt c 2≤ -3) :
    cnt r 0=0 ∧ G A r c≤(n:ℤ)-3*cnt c 2-3 := by
  have hq : cnt c 1=0 := by
    unfold cnt
    apply sum_eq_zero
    intro j _
    rcases hc j with h | h <;> simp [I,h]
  have hc' : ∀ j, 0≤c j ∧ c j≤2 := by intro j; rcases hc j with h | h <;> omega
  have ht := cnt_sum c hc'
  have h := backward_weak_charge A r c hA hr hc
  have hm := (total_mass_bound A r c hA).2.2
  have hann := cnt_nn r 0
  have hg := G_nonneg A r c
  by_cases he : cnt r 0=0
  · rw [he,zero_mul] at hm
    omega
  · have he1 : cnt r 0=1 := by omega
    rw [he1,one_mul] at hm
    omega

end WeakWitness
end MyersonSupportReserveCut

namespace MyersonSupportReserveCut
section WeakMajority
variable {n : ℕ}

@[expose] public def word (c : ix n → ℤ) (j : ix n) : ℤ := if c j=2 then 2 else 1
@[expose] public def repeated (v c : ix n → ℤ) : Prop := ∀ j, v j=word c j
@[expose] public noncomputable def repeatCount (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : ℤ :=
  by classical exact ∑ i, I (r i≠0 ∧ repeated (A i) c)
@[expose] public def denseCount (A : ix n → ix n → ℤ) (r : ix n → ℤ) : ℤ :=
  ∑ i, I (r i≠0 ∧ rz A i=0)

public theorem word_sum (c : ix n → ℤ) : (∑ j, word c j)=(n:ℤ)+cnt c 2 := by
  calc
    _ = ∑ j, (1+I (c j=2)) := by
      apply sum_congr rfl
      intro j _
      by_cases h : c j=2 <;> simp [word,I,h]
    _ = _ := by rw [sum_add_distrib]; simp [cnt]

theorem row_zero_iff (v : ix n → ℤ) : zcount v=0 ↔ ∀ j, v j≠0 := by
  exact ⟨fun h j => cnt_zero v 0 h j,fun h => by unfold zcount; simp [I,h]⟩

theorem dense_raw1 (v s : ℤ) (hv : 0≤v ∧ v≤2) (hn : v≠0)
    (hs : s=0 ∨ s=2) :
    raw v 1 s=I (v≠(if s=2 then 2 else 1)) ∧
    v-(if s=2 then 2 else 1)=raw v 1 s-2*I (s=2 ∧ v=1) := by
  have hh : v=1 ∨ v=2 := by omega
  rcases hh with hv | hv <;> rcases hs with hs | hs <;>
    norm_num [hv,hs,raw,I]

theorem dense_raw2 (v s : ℤ) (hv : 0≤v ∧ v≤2) (hn : v≠0)
    (hs : s=0 ∨ s=2) :
    I (s=2)≤raw v 2 s := by
  have hh : v=1 ∨ v=2 := by omega
  rcases hh with hv | hv <;> rcases hs with hs | hs <;>
    norm_num [hv,hs,raw,I]

public theorem defect_zero_iff (v c : ix n → ℤ)
    (hv : ∀ j, 0≤v j ∧ v j≤2) (hc : ∀ j, c j=0 ∨ c j=2) :
    defect v c=0 ↔ repeated v c := by
  have hz : 0≤zcount v := sum_nonneg (fun j _ => (ind_bounds _).1)
  have hw := k_w _ hz
  have h1 : 0≤∑ j, raw (v j) 1 (c j) := sum_nonneg (fun j _ => raw_nn _ _ _)
  have h2 : 0≤∑ j, raw (v j) 2 (c j) := sum_nonneg (fun j _ => raw_nn _ _ _)
  constructor
  · intro h
    unfold defect at h
    have hA : (∑ j, raw (v j) 1 (c j))+w (zcount v)=0 := by
      have hh := hw.2.2.1
      omega
    have hz0 : zcount v=0 := by
      have hh := hw.2.2.1
      have hi := hw.2.2.2.1
      omega
    have hvn := (row_zero_iff v).1 hz0
    have hsum : (∑ j, raw (v j) 1 (c j))=0 := by
      have := hw.2.2.1
      omega
    intro j
    have hh : raw (v j) 1 (c j) ≤ ∑ j, raw (v j) 1 (c j) :=
      single_le_sum (fun j _ => raw_nn _ _ _) (mem_univ j)
    rw [hsum,(dense_raw1 _ _ (hv j) (hvn j) (hc j)).1] at hh
    by_contra hn
    change v j≠(if c j=2 then 2 else 1) at hn
    simp [I,hn] at hh
  · intro h
    have hvn : ∀ j, v j≠0 := by
      intro j
      rw [h j]
      unfold word
      split <;> omega
    have hz0 := (row_zero_iff v).2 hvn
    have hsum : (∑ j, raw (v j) 1 (c j))=0 := by
      apply sum_eq_zero
      intro j _
      rw [(dense_raw1 _ _ (hv j) (hvn j) (hc j)).1]
      have hh := h j
      change v j=(if c j=2 then 2 else 1) at hh
      simp [I,hh]
    unfold defect
    rw [hz0,hsum]
    have hw0 : w 0=0 := by decide
    rw [hw0]
    omega

public theorem dense_defect_ge_two (v c : ix n → ℤ)
    (hv : ∀ j, 0≤v j ∧ v j≤2) (hc : ∀ j, c j=0 ∨ c j=2)
    (hn : zcount v=0) (hf : 1≤cnt c 2)
    (hmod : (∑ j, v j)%3=((n:ℤ)+cnt c 2)%3)
    (hnot : ¬ repeated v c) :
    2≤defect v c := by
  have hvn := (row_zero_iff v).1 hn
  have h2 : cnt c 2≤∑ j, raw (v j) 2 (c j) :=
    sum_le_sum (fun j _ => dense_raw2 _ _ (hv j) (hvn j) (hc j))
  have hdiff : (∑ j, v j)-((n:ℤ)+cnt c 2) =
      (∑ j, raw (v j) 1 (c j))-2*∑ j, I (c j=2 ∧ v j=1) := by
    rw [←word_sum c,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl (fun j _ => (dense_raw1 _ _ (hv j) (hvn j) (hc j)).2)
  have hcnt : 0≤∑ j, I (c j=2 ∧ v j=1) :=
    sum_nonneg (fun j _ => (ind_bounds _).1)
  have hcnt2 : (∑ j, I (c j=2 ∧ v j=1))≤∑ j, raw (v j) 1 (c j) := by
    apply sum_le_sum
    intro j _
    have hh := (dense_raw1 _ _ (hv j) (hvn j) (hc j)).1
    rw [hh]
    by_cases h : c j=2 <;> by_cases h1 : v j=1 <;> simp [I,h,h1] <;> (split <;> omega)
  have hnn := defect_nonneg v c
  have hne : defect v c≠0 := fun h => hnot ((defect_zero_iff v c hv hc).1 h)
  unfold defect at *
  rw [hn,show w 0=0 by decide,add_zero] at *
  omega

theorem repeatCount_nonneg (A : ix n → ix n → ℤ) (r c : ix n → ℤ) :
    0≤repeatCount A r c := by
  classical
  exact sum_nonneg (fun i _ => (ind_bounds _).1)

public theorem repeatCount_pos_witness (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hh : 0<repeatCount A r c) : ∃ i, r i≠0 ∧ repeated (A i) c := by
  classical
  by_contra h
  push_neg at h
  have hh0 : repeatCount A r c=0 := by
    unfold repeatCount
    apply sum_eq_zero
    intro i _
    by_cases hr : r i=0
    · simp [I,hr]
    · have hn := h i hr
      simp [I,hr,hn]
  omega

public theorem defect_count_bound (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2) (hc : ∀ j, c j=0 ∨ c j=2) :
    (n:ℤ)-cnt r 0-repeatCount A r c≤G A r c := by
  classical
  have hh : ∀ i, 1-I (r i=0)-I (r i≠0 ∧ repeated (A i) c)≤I (r i≠0)*defect (A i) c := by
    intro i
    have hn := defect_nonneg (A i) c
    by_cases hr : r i=0
    · simp [I,hr]
    · by_cases hrep : repeated (A i) c
      · simp [I,hr,hrep,hn]
      · have hne : defect (A i) c≠0 := fun h => hrep ((defect_zero_iff (A i) c (hA i) hc).1 h)
        simp [I,hr,hrep]
        omega
  have hs := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => hh i)
  rw [sum_sub_distrib,sum_sub_distrib] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  exact hs

public theorem dense_defect_count_bound (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2) (hc : ∀ j, c j=0 ∨ c j=2)
    (hf : 1≤cnt c 2)
    (hmod : ∀ i, (∑ j, A i j)%3=((n:ℤ)+cnt c 2)%3) :
    (n:ℤ)-cnt r 0+denseCount A r-2*repeatCount A r c≤G A r c := by
  classical
  have hh : ∀ i, 1-I (r i=0)+I (r i≠0 ∧ rz A i=0)-2*I (r i≠0 ∧ repeated (A i) c)
      ≤ I (r i≠0)*defect (A i) c := by
    intro i
    have hn := defect_nonneg (A i) c
    by_cases hr : r i=0
    · simp [I,hr]
    · by_cases hrep : repeated (A i) c
      · by_cases hz : rz A i=0 <;> simp [I,hr,hrep,hz] <;> omega
      · by_cases hz : rz A i=0
        · have h2 := dense_defect_ge_two (A i) c (hA i) hc hz hf (hmod i) hrep
          simp [I,hr,hrep,hz]
          omega
        · have hne : defect (A i) c≠0 := fun h => hrep ((defect_zero_iff (A i) c (hA i) hc).1 h)
          simp [I,hr,hrep,hz]
          omega
  have hs := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => hh i)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  exact hs

theorem no_empty_support (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m+2) (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hc : ∀ j, c j=0 ∨ c j=2)
    (hR : ∀ i, (∑ j, A i j)%3=0) (hRn : ∀ i, ∃ j, A i j≠0)
    (hf : cnt c 2=0) :
    (n:ℤ)-cnt r 0≤G A r c ∧ 3*cnt r 0≤E A r c := by
  classical
  have hrep : ∀ i, ¬ repeated (A i) c := by
    intro i h
    have hh : (∑ j, A i j)=∑ j, word c j := sum_congr rfl (fun j _ => h j)
    rw [word_sum c,hf,add_zero] at hh
    have hm := hR i
    omega
  have hh : repeatCount A r c=0 := by
    unfold repeatCount
    apply sum_eq_zero
    intro i _
    simp [I,hrep i]
  have hbound := defect_count_bound A r c hA hc
  have hc0 : ∀ j, c j=0 := by
    intro j
    rcases hc j with h | h
    · exact h
    · exact False.elim (cnt_zero c 2 hf j h)
  have hmass : ∀ i, 3≤outsideMass (A i) c := by
    intro i
    have h := (line_budget (A i) m hn (hA i) (hR i) (hRn i)).2.2.1
    unfold outsideMass
    simpa [I,hc0] using h
  have hsum : (∑ i, I (r i=0)*3)≤E A r c :=
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hmass i) (ind_bounds _).1)
  rw [←sum_mul] at hsum
  change cnt r 0*3≤E A r c at hsum
  omega

public theorem penalty_nonneg (A : ix n → ix n → ℤ) (r : ix n → ℤ) :
    0≤penalty A r := sum_nonneg (fun i _ => mul_nonneg (ind_bounds _).1 (k_w _ (rz_nn A i)).1)

theorem nonempty_support_of_negative (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m+2) (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, c j=0 ∨ c j=2)
    (hR : ∀ i, (∑ j, A i j)%3=0) (hRn : ∀ i, ∃ j, A i j≠0)
    (hneg : score A r c+(n:ℤ)-2*(cnt r 0+cnt c 0)+cnt r 2+cnt c 2<0 ∨
      score (trans A) c r+(n:ℤ)-2*(cnt r 0+cnt c 0)+cnt r 2+cnt c 2<0) :
    1≤cnt c 2 := by
  have hf := cnt_nn c 2
  by_contra h
  have hf0 : cnt c 2=0 := by omega
  have hq : cnt c 1=0 := by
    unfold cnt
    apply sum_eq_zero
    intro j _
    rcases hc j with h | h <;> simp [I,h]
  have hc' : ∀ j, 0≤c j ∧ c j≤2 := by intro j; rcases hc j with h | h <;> omega
  have ht := cnt_sum c hc'
  have hh := no_empty_support A r c m hn hA hc hR hRn hf0
  have hp := penalty_nonneg A r
  rcases hneg with hn | hn
  · have h1 := forward_weak_charge A r c hA hr hc
    omega
  · have h1 := backward_weak_charge A r c hA hr hc
    omega

theorem weak_majority_of_budget (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m+2) (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hc : ∀ j, c j=0 ∨ c j=2) (hf : 1≤cnt c 2)
    (hR : ∀ i, (∑ j, A i j)%3=0)
    (hbudget : G A r c≤(n:ℤ)-3*cnt c 2-1-cnt r 0+cnt r 0)
    (he : cnt r 0≤1) :
    3*cnt c 2≤repeatCount A r c ∧ cnt c 2%3=1 ∧
    denseCount A r+cnt r 0<2*repeatCount A r c := by
  have hb := defect_count_bound A r c hA hc
  have hh : 0<repeatCount A r c := by omega
  obtain ⟨i,hi,hrep⟩ := repeatCount_pos_witness A r c hh
  have hw : (∑ j, A i j)=∑ j, word c j := sum_congr rfl (fun j _ => hrep j)
  rw [word_sum] at hw
  have hmod : ((n:ℤ)+cnt c 2)%3=0 := by rw [←hw]; exact hR i
  have hdb := dense_defect_count_bound A r c hA hc hf (fun j => by rw [hmod]; exact hR j)
  omega

end WeakMajority
end MyersonSupportReserveCut

namespace MyersonSupportReserveCut
section WitnessAssembly
variable {n : ℕ}
@[expose] public def allDense (A : ix n → ix n → ℤ) : ℤ := ∑ i, I (rz A i=0)

public theorem allDense_le (A : ix n → ix n → ℤ) (r : ix n → ℤ) :
    allDense A≤denseCount A r+cnt r 0 := by
  unfold allDense denseCount cnt
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : r i=0 <;> by_cases h0 : rz A i=0 <;> simp [I,h,h0]

@[expose] public def WeakCert (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : Prop :=
  (∀ i, 0≤r i ∧ r i≤2) ∧ (∀ j, c j=0 ∨ c j=2) ∧ cnt r 0≤1 ∧
  1≤cnt c 2 ∧ cnt c 2%3=1 ∧ G A r c≤(n:ℤ)-3*cnt c 2-1 ∧
  3*cnt c 2≤repeatCount A r c ∧ allDense A<2*repeatCount A r c

theorem weakCert_of_actual_negative_cut (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m+2) (hsize : 8≤(n:ℤ))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, 0≤c j ∧ c j≤2)
    (hR : ∀ i, (∑ j, A i j)%3=0) (hC : ∀ j, (∑ i, A i j)%3=0)
    (hRn : ∀ i, ∃ j, A i j≠0) (hCn : ∀ j, ∃ i, A i j≠0)
    (hneg : (∑ i, capR m (A i) (r i))+(∑ j, capC m (fun i => A i j) (c j))+
       (∑ i, ∑ j, cross (A i j) (r i) (c j))<(∑ i, t (A i))) :
    WeakCert A r c ∨ WeakCert (trans A) c r := by
  have hcut := actual_negative_cut_small A r c m hn hsize hA hr hc hR hC hRn hCn hneg
  have hid := actual_cut_identity A r c m hn hA hr hc hR hC hRn hCn
  have hs : score A r c+(n:ℤ)-2*(cnt r 0+cnt c 0)+cnt r 2+cnt c 2≤ -3 := by omega
  rcases hcut with ⟨ha,hq⟩ | ⟨hp,hb⟩
  · left
    have hcs : ∀ j, c j=0 ∨ c j=2 := by
      intro j
      have h := hc j
      have hh := cnt_zero c 1 hq j
      omega
    have hf := nonempty_support_of_negative A r c m hn hA hr hcs hR hRn (Or.inl (by omega))
    have hg0 := small_forward_budget A r c hA hr hcs ha hs
    have hg : G A r c≤(n:ℤ)-3*cnt c 2-1 := by rcases hg0 with h | h <;> omega
    have hm := weak_majority_of_budget A r c m hn hA hcs hf hR (by omega) ha
    have hd := allDense_le A r
    exact ⟨hr,hcs,ha,hf,hm.2.1,hg,hm.1,by omega⟩
  · right
    have hrs : ∀ i, r i=0 ∨ r i=2 := by
      intro i
      have h := hr i
      have hh := cnt_zero r 1 hb i
      omega
    have hhA : ∀ i j, 0≤trans A i j ∧ trans A i j≤2 := fun i j => hA j i
    have hhs : score (trans (trans A)) r c+(n:ℤ)-2*(cnt c 0+cnt r 0)+cnt c 2+cnt r 2≤ -3 := by
      change score A r c+(n:ℤ)-2*(cnt c 0+cnt r 0)+cnt c 2+cnt r 2≤ -3
      omega
    have hf := nonempty_support_of_negative (trans A) c r m hn hhA hc hrs hC hCn (Or.inr (by omega))
    have hg0 := small_backward_budget (trans A) c r hhA hc hrs hp hf hhs
    have hg : G (trans A) c r≤(n:ℤ)-3*cnt r 2-1 := by omega
    have hm := weak_majority_of_budget (trans A) c r m hn hhA hrs hf hC (by omega) hp
    have hd := allDense_le (trans A) c
    exact ⟨hc,hrs,hp,hf,hm.2.1,hg,hm.1,by omega⟩

@[expose] public def opp (A : ix n → ix n → ℤ) : ix n → ix n → ℤ := fun i j => (-A i j)%3

theorem opp_zero_iff (A : ix n → ix n → ℤ) (i j : ix n)
    (hA : 0≤A i j ∧ A i j≤2) : opp A i j=0 ↔ A i j=0 := by
  unfold opp
  omega

theorem allDense_opp (A : ix n → ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2) : allDense (opp A)=allDense A := by
  unfold allDense
  apply sum_congr rfl
  intro i _
  have h : rz (opp A) i=rz A i := by
    unfold rz
    apply sum_congr rfl
    intro j _
    simp [I,opp_zero_iff A i j (hA i j)]
  rw [h]

public theorem repeatCount_le_size (A : ix n → ix n → ℤ) (r c : ix n → ℤ) :
    repeatCount A r c≤(n:ℤ) := by
  classical
  have h : repeatCount A r c≤∑ _i : ix n, (1:ℤ) :=
    sum_le_sum (fun i _ => (ind_bounds _).2)
  simpa using h

theorem repeated_dense (v c : ix n → ℤ) (hrep : repeated v c) : zcount v=0 := by
  apply (row_zero_iff v).2
  intro j
  rw [hrep j]
  unfold word
  split <;> omega

theorem two_majorities_intersect (A : ix n → ix n → ℤ) (r c u v : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (h1 : allDense A<2*repeatCount A r c)
    (h2 : allDense (opp A)<2*repeatCount (opp A) u v) :
    ∃ i, (r i≠0 ∧ repeated (A i) c) ∧ (u i≠0 ∧ repeated (opp A i) v) := by
  classical
  rw [allDense_opp A hA] at h2
  by_contra h
  have hh : ∀ i, I (r i≠0 ∧ repeated (A i) c)+I (u i≠0 ∧ repeated (opp A i) v)≤I (rz A i=0) := by
    intro i
    by_cases h1 : r i≠0 ∧ repeated (A i) c
    · have h2 : ¬ (u i≠0 ∧ repeated (opp A i) v) := by
        intro h2
        exact h ⟨i,h1,h2⟩
      have hz : rz A i=0 := repeated_dense (A i) c h1.2
      simp [I,h1,h2,hz]
    · by_cases h2 : u i≠0 ∧ repeated (opp A i) v
      · have hz : rz (opp A) i=0 := repeated_dense (opp A i) v h2.2
        have he : rz (opp A) i=rz A i := by
          unfold rz
          apply sum_congr rfl
          intro j _
          simp [I,opp_zero_iff A i j (hA i j)]
        rw [he] at hz
        simp [I,h1,h2,hz]
      · simp [I,h1,h2]
        exact (ind_bounds _).1
  have hs := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => hh i)
  rw [sum_add_distrib] at hs
  change repeatCount A r c+repeatCount (opp A) u v≤allDense A at hs
  omega

theorem opposite_words (A : ix n → ix n → ℤ) (i j : ix n) (c v : ix n → ℤ)
    (h1 : A i j=word c j) (h2 : opp A i j=word v j) :
    I (c j=2)+I (v j=2)=1 := by
  unfold opp at h2
  unfold word at h1 h2
  by_cases hc : c j=2 <;> by_cases hv : v j=2 <;>
    simp [hc,hv] at h1 h2 <;> simp [I,hc,hv] <;> omega

theorem same_axis_weak_impossible (A : ix n → ix n → ℤ) (r c u v : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2) (hn : 0<(n:ℤ))
    (h1 : WeakCert A r c) (h2 : WeakCert (opp A) u v) : False := by
  obtain ⟨_,_,_,_,_,_,hf,hd⟩ := h1
  obtain ⟨_,_,_,_,_,_,hg,he⟩ := h2
  obtain ⟨i,hri,hui⟩ := two_majorities_intersect A r c u v hA hd he
  have hsum : cnt c 2+cnt v 2=(n:ℤ) := by
    unfold cnt
    rw [←sum_add_distrib]
    calc
      _ = ∑ _j : ix n, (1:ℤ) :=
        sum_congr rfl (fun j _ => opposite_words A i j c v (hri.2 j) (hui.2 j))
      _ = _ := by simp
  have hh := repeatCount_le_size A r c
  have hi := repeatCount_le_size (opp A) u v
  omega

-- Opposite axes: a nonempty rectangular intersection forces one of two complementary nestings.
theorem opposite_axis_nesting (A : ix n → ix n → ℤ) (r c u v : ix n → ℤ)
    (h1 : WeakCert A r c) (h2 : WeakCert (trans (opp A)) u v) :
    ((∀ j, u j≠0 ∧ repeated (trans (opp A) j) v → c j=2) ∧
     (∀ i, r i≠0 ∧ repeated (A i) c → v i≠2)) ∨
    ((∀ j, u j≠0 ∧ repeated (trans (opp A) j) v → c j≠2) ∧
     (∀ i, r i≠0 ∧ repeated (A i) c → v i=2)) := by
  have hf := h1.2.2.2.1
  have hg := h2.2.2.2.1
  have hh := h1.2.2.2.2.2.2.1
  have hi := h2.2.2.2.2.2.2.1
  obtain ⟨i0,hir,hiw⟩ := repeatCount_pos_witness A r c (by omega)
  obtain ⟨j0,hju,hjw⟩ := repeatCount_pos_witness (trans (opp A)) u v (by omega)
  have hpair : ∀ i j, repeated (A i) c → repeated (trans (opp A) j) v →
      I (c j=2)+I (v i=2)=1 := by
    intro i j hri hrj
    have hA := hri j
    have hB := hrj i
    change (-A i j)%3=word v i at hB
    unfold word at hA hB
    by_cases hc : c j=2 <;> by_cases hv : v i=2 <;>
      simp [hc,hv] at hA hB <;> simp [I,hc,hv] <;> omega
  by_cases hj : c j0=2
  · left
    have h0 := hpair i0 j0 hiw hjw
    have hv0 : v i0≠2 := by
      intro hv
      simp [I,hj,hv] at h0
    refine ⟨?_,?_⟩
    · intro j hjr
      have hp := hpair i0 j hiw hjr.2
      by_contra h
      simp [I,h,hv0] at hp
    · intro i hir
      have hp := hpair i j0 hir.2 hjw
      intro h
      simp [I,hj,h] at hp
  · right
    have h0 := hpair i0 j0 hiw hjw
    have hv0 : v i0=2 := by
      by_contra hv
      simp [I,hj,hv] at h0
    refine ⟨?_,?_⟩
    · intro j hjr h
      have hp := hpair i0 j hiw hjr.2
      simp [I,h,hv0] at hp
    · intro i hir
      have hp := hpair i j0 hir.2 hjw
      by_contra h
      simp [I,hj,h] at hp

end WitnessAssembly
end MyersonSupportReserveCut

namespace MyersonSupportReserveCut
section NestingBudget
variable {n : ℕ}

theorem one_C_raw (a c : ℤ) (h : c=0 ∨ c=2) :
    I (c=2 ∧ a=1)≤raw a 1 c ∧ I (c=2 ∧ a=1)≤raw a 2 c := by
  by_cases ha : a=1
  · rcases h with hc | hc <;> norm_num [ha,hc,I,raw]
  · simp [I,ha]
    exact ⟨raw_nn _ _ _,raw_nn _ _ _⟩

theorem ones_C_defect (v c : ix n → ℤ) (hc : ∀ j, c j=0 ∨ c j=2) :
    (∑ j, I (c j=2 ∧ v j=1))≤defect v c := by
  have h1 := sum_le_sum (s:=univ) (fun j (_ : j∈univ) => (one_C_raw (v j) (c j) (hc j)).1)
  have h2 := sum_le_sum (s:=univ) (fun j (_ : j∈univ) => (one_C_raw (v j) (c j) (hc j)).2)
  have hz : 0≤zcount v := sum_nonneg (fun j _ => (ind_bounds _).1)
  have hw := (k_w _ hz).2.2.1
  unfold defect
  omega

theorem primary_C_mass_budget (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (h : WeakCert A r c) :
    (∑ i, ∑ j, I (c j=2 ∧ A i j=1))≤(n:ℤ)-2*cnt c 2-1 := by
  have hc := h.2.1
  have he := h.2.2.1
  have hf := h.2.2.2.1
  have hg := h.2.2.2.2.2.1
  have hrow : ∀ i, (∑ j, I (c j=2 ∧ A i j=1))≤
      I (r i≠0)*defect (A i) c+I (r i=0)*cnt c 2 := by
    intro i
    by_cases hi : r i=0
    · have hh : (∑ j, I (c j=2 ∧ A i j=1))≤cnt c 2 := by
        unfold cnt
        apply sum_le_sum
        intro j _
        by_cases h1 : c j=2 <;> by_cases h2 : A i j=1 <;> simp [I,h1,h2]
      simpa [I,hi] using hh
    · simpa [I,hi] using ones_C_defect (A i) c hc
  have hh := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => hrow i)
  rw [sum_add_distrib,←sum_mul] at hh
  change (∑ i, ∑ j, I (c j=2 ∧ A i j=1))≤G A r c+cnt r 0*cnt c 2 at hh
  have hp := mul_le_mul_of_nonneg_right he (by omega : 0≤cnt c 2)
  omega

theorem raw_two_inside (a s : ℤ) (ha : 0≤a ∧ a≤2) (hn : a≠0) (hs : s=2) :
    1≤raw a 2 s := by
  have h : a=1 ∨ a=2 := by omega
  rcases h with h | h <;> norm_num [raw,I,h,hs]

theorem secondary_defect_of_hit (A : ix n → ix n → ℤ) (r c v : ix n → ℤ) (j : ix n)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hv : ∀ i, v i=0 ∨ v i=2)
    (hh : 2≤repeatCount A r c)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2)
    (hj : c j≠2) (hit : ∃ i, v i=2 ∧ A i j≠0) :
    2≤defect (trans (opp A) j) v := by
  classical
  let B := trans (opp A)
  have hfirst : repeatCount A r c≤∑ i, raw (B j i) 1 (v i) := by
    apply sum_le_sum
    intro i _
    by_cases hri : r i≠0 ∧ repeated (A i) c
    · have hvi : v i=0 := by rcases hv i with h | h; exact h; exact False.elim (hR i hri h)
      have ha : A i j=1 := by have h := hri.2 j; simpa [word,hj] using h
      have hb : B j i=2 := by change (-A i j)%3=2; omega
      norm_num [I,hri,hb,hvi,raw]
    · simpa [I,hri] using raw_nn (B j i) 1 (v i)
  obtain ⟨i,hi,hni⟩ := hit
  have hbi : 0≤B j i ∧ B j i≤2 := by change 0≤(-A i j)%3 ∧ (-A i j)%3≤2; omega
  have hbni : B j i≠0 := by
    change opp A i j≠0
    exact fun h => hni ((opp_zero_iff A i j (hA i j)).1 h)
  have htwo := raw_two_inside (B j i) (v i) hbi hbni hi
  have hsum : raw (B j i) 2 (v i)≤∑ i, raw (B j i) 2 (v i) :=
    single_le_sum (fun i _ => raw_nn _ _ _) (mem_univ i)
  have hz : 0≤zcount (B j) := sum_nonneg (fun i _ => (ind_bounds _).1)
  have hw := (k_w _ hz).2.2.1
  unfold defect
  change 2≤min ((∑ i, raw (B j i) 1 (v i))+w (zcount (B j))) ((∑ i, raw (B j i) 2 (v i))+1)
  omega

@[expose] public noncomputable def hitCount (A : ix n → ix n → ℤ) (c v : ix n → ℤ) : ℤ :=
  by classical exact ∑ j, I (c j≠2 ∧ ∃ i, v i=2 ∧ A i j≠0)

theorem secondary_outside_support_budget (A : ix n → ix n → ℤ) (r c u v : ix n → ℤ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (h1 : WeakCert A r c) (h2 : WeakCert (trans (opp A)) u v)
    (hJ : ∀ j, u j≠0 ∧ repeated (trans (opp A) j) v → c j=2)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2) :
    hitCount A c v≤repeatCount (trans (opp A)) u v-3*cnt v 2+1 := by
  classical
  let B := trans (opp A)
  have hv := h2.2.1
  have he := h2.2.2.1
  have hf := h1.2.2.2.1
  have hh := h1.2.2.2.2.2.2.1
  have hg := h2.2.2.2.2.2.1
  have hB : ∀ j i, 0≤B j i ∧ B j i≤2 := by
    intro j i
    change 0≤(-A i j)%3 ∧ (-A i j)%3≤2
    omega
  have hline : ∀ j, 1-2*I (u j=0)-I (u j≠0 ∧ repeated (B j) v)+
      I (c j≠2 ∧ ∃ i, v i=2 ∧ A i j≠0)≤I (u j≠0)*defect (B j) v := by
    intro j
    by_cases hu : u j=0
    · simp [I,hu]
      split <;> omega
    · by_cases hre : repeated (B j) v
      · have hcj := hJ j ⟨hu,hre⟩
        simp [I,hu,hre,hcj]
        exact defect_nonneg _ _
      · have hg0 := defect_nonneg (B j) v
        have hgne : defect (B j) v≠0 := fun h => hre ((defect_zero_iff (B j) v (hB j) hv).1 h)
        by_cases hb : c j≠2 ∧ ∃ i, v i=2 ∧ A i j≠0
        · have htwo := secondary_defect_of_hit A r c v j hA hv (by omega) hR hb.1 hb.2
          simp [I,hu,hre,hb]
          exact htwo
        · simp [I,hu,hre,hb]
          omega
  have hsum := sum_le_sum (s:=univ) (fun j (_ : j∈univ) => hline j)
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum] at hsum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  change (n:ℤ)-2*cnt u 0-repeatCount B u v+hitCount A c v≤G B u v at hsum
  change G B u v≤(n:ℤ)-3*cnt v 2-1 at hg
  change hitCount A c v≤repeatCount B u v-3*cnt v 2+1
  omega

end NestingBudget
end MyersonSupportReserveCut

namespace MyersonSupportReserveCut
section GraphCut
variable {n : ℕ}

-- Membership of the four vertex groups in an arbitrary source-side cut.
-- Source is included, sink excluded; no normalized shape is assumed.
@[expose] public def rowStatus (r r2 : Bool) : ℤ := if r then (if r2 then 2 else 1) else 0
@[expose] public def colStatus (c c2 : Bool) : ℤ := if c then 0 else (if c2 then 1 else 2)

@[expose] public def graphRowCost (m : ℤ) (v : ix n → ℤ) (r r2 : Bool) : ℤ :=
  I (r=false)*t v+I (r=true ∧ r2=false)*(2*m-t v-k (zcount v))
@[expose] public def graphColCost (m : ℤ) (v : ix n → ℤ) (c c2 : Bool) : ℤ :=
  I (c=true)*(t v+k (zcount v))+I (c2=true ∧ c=false)*(2*m-t v-k (zcount v))
@[expose] public def graphCellCost (v : ℤ) (r r2 c c2 : Bool) : ℤ :=
  I ((v=1 ∧ r=true ∧ c=false) ∨ (v=2 ∧ r2=true ∧ c2=false))

public theorem rowStatus_range (r r2 : Bool) : 0≤rowStatus r r2 ∧ rowStatus r r2≤2 := by
  cases r <;> cases r2 <;> norm_num [rowStatus]
public theorem colStatus_range (c c2 : Bool) : 0≤colStatus c c2 ∧ colStatus c c2≤2 := by
  cases c <;> cases c2 <;> norm_num [colStatus]

theorem graph_row_normalization (m : ℤ) (v : ix n → ℤ) (r r2 : Bool) :
    graphRowCost m v r r2=capR m v (rowStatus r r2) := by
  cases r <;> cases r2 <;> simp [graphRowCost,capR,rowStatus,I]
theorem graph_col_normalization (m : ℤ) (v : ix n → ℤ) (c c2 : Bool) :
    graphColCost m v c c2=capC m v (colStatus c c2) := by
  cases c <;> cases c2 <;> simp [graphColCost,capC,colStatus,I]
public theorem graph_cell_normalization (v : ℤ) (r r2 c c2 : Bool) :
    cross v (rowStatus r r2) (colStatus c c2)≤graphCellCost v r r2 c c2 := by
  by_cases h1 : v=1 <;> by_cases h2 : v=2 <;>
    cases r <;> cases r2 <;> cases c <;> cases c2 <;>
    simp_all [cross,graphCellCost,rowStatus,colStatus,I]

@[expose] public def graphCut (A : ix n → ix n → ℤ) (m : ℤ)
    (r r2 c c2 : ix n → Bool) : ℤ :=
  (∑ i, graphRowCost m (A i) (r i) (r2 i))+
  (∑ j, graphColCost m (fun i => A i j) (c j) (c2 j))+
  ∑ i, ∑ j, graphCellCost (A i j) (r i) (r2 i) (c j) (c2 j)

theorem graph_cut_normalization (A : ix n → ix n → ℤ) (m : ℤ)
    (r r2 c c2 : ix n → Bool) :
    (∑ i, capR m (A i) (rowStatus (r i) (r2 i)))+
    (∑ j, capC m (fun i => A i j) (colStatus (c j) (c2 j)))+
    (∑ i, ∑ j, cross (A i j) (rowStatus (r i) (r2 i)) (colStatus (c j) (c2 j)))≤
    graphCut A m r r2 c c2 := by
  have hr : (∑ i, graphRowCost m (A i) (r i) (r2 i)) = ∑ i, capR m (A i) (rowStatus (r i) (r2 i)) :=
    sum_congr rfl (fun i _ => graph_row_normalization m (A i) (r i) (r2 i))
  have hc : (∑ j, graphColCost m (fun i => A i j) (c j) (c2 j)) = ∑ j, capC m (fun i => A i j) (colStatus (c j) (c2 j)) :=
    sum_congr rfl (fun j _ => graph_col_normalization m (fun i => A i j) (c j) (c2 j))
  have hx := sum_le_sum (s:=univ) (fun i (_ : i ∈ univ) =>
    sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => graph_cell_normalization (A i j) (r i) (r2 i) (c j) (c2 j)))
  unfold graphCut
  omega

theorem weakCert_of_graph_cut (A : ix n → ix n → ℤ) (m : ℤ)
    (r r2 c c2 : ix n → Bool)
    (hn : (n:ℤ)=3*m+2) (hsize : 8≤(n:ℤ))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hR : ∀ i, (∑ j, A i j)%3=0) (hC : ∀ j, (∑ i, A i j)%3=0)
    (hRn : ∀ i, ∃ j, A i j≠0) (hCn : ∀ j, ∃ i, A i j≠0)
    (hneg : graphCut A m r r2 c c2 < ∑ i, t (A i)) :
    WeakCert A (fun i => rowStatus (r i) (r2 i)) (fun j => colStatus (c j) (c2 j)) ∨
    WeakCert (trans A) (fun j => colStatus (c j) (c2 j)) (fun i => rowStatus (r i) (r2 i)) := by
  have hh := graph_cut_normalization A m r r2 c c2
  exact weakCert_of_actual_negative_cut A _ _ m hn hsize hA
    (fun i => rowStatus_range (r i) (r2 i)) (fun j => colStatus_range (c j) (c2 j))
    hR hC hRn hCn (by omega)

end GraphCut
end MyersonSupportReserveCut

namespace MyersonSupportLowerReserve

@[expose] public def reserve (z : ℤ) : ℤ := if z ≤ 1 then 0 else (z+2)/3
def zeroCost (z : ℤ) : ℤ := 2*z-3*reserve z

theorem reserve_bounds (z : ℤ) (hz : 0 ≤ z) :
    0 ≤ reserve z ∧ 0 ≤ zeroCost z ∧ z ≤ 2*zeroCost z ∧
    z-2 ≤ zeroCost z ∧ (0 < z → 1 ≤ zeroCost z) ∧
    (zeroCost z = 1 ↔ z = 2) ∧ (2 ≤ z → z ≤ 3*reserve z) := by
  unfold zeroCost reserve
  split <;> omega

theorem line_caps (a b z m : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hs : a+b+z=3*m+2) (hnz : 0<a+b) (hr : (a+2*b)%3=0) :
    0 ≤ (2*a+b-3)/3 ∧
    0 ≤ 2*m-(2*a+b-3)/3-reserve z ∧
    3*(2*m-(2*a+b-3)/3)=b+2*z-1 := by
  unfold reserve
  split <;> omega

theorem large_forward (n a p : ℤ) (hn : 20 ≤ n) (ha : 2 ≤ a)
    (hap : a ≤ p) (hp : p ≤ n) (hex : a ≠ 2 ∨ p ≤ n-2) :
    0 ≤ (a-4)*p+2*n-2*a := by
  by_cases h2 : a=2
  · subst a
    simp at hex
    omega
  by_cases h3 : a=3
  · subst a
    omega
  have h4 : 0 ≤ a-4 := by omega
  have hpp : 0 ≤ p := by omega
  have hm := mul_nonneg h4 hpp
  nlinarith

theorem large_reverse (n a p : ℤ) (hn : 20 ≤ n) (hp : 2 ≤ p)
    (hpa : p ≤ a) (ha : a ≤ n) :
    0 ≤ (p-3)*a+2*n-3*p := by
  by_cases h2 : p=2
  · subst p
    omega
  have hm := mul_nonneg (show 0 ≤ p-3 by omega) (show 0 ≤ a-p by omega)
  have hs := sq_nonneg (p-3)
  nlinarith

theorem mixed_small_forward (n a p e r : ℤ) (hn : 20 ≤ n)
    (ha : 0 ≤ a ∧ a ≤ 1) (hp : 0 ≤ p ∧ p ≤ n-1)
    (he : 0 ≤ e ∧ e ≤ p) (he0 : a=0 → e=0) (hr : 0 ≤ r) :
    -1 ≤ a*p-e+2*n-3*a-2*p+r := by
  by_cases h : a=0
  · have h0 := he0 h
    subst a
    simp at *
    omega
  have h1 : a=1 := by omega
  subst a
  omega

theorem mixed_small_reverse (n a p e c : ℤ) (hn : 20 ≤ n)
    (hp : 0 ≤ p ∧ p ≤ 1) (ha : 0 ≤ a ∧ a ≤ n-1)
    (he : 0 ≤ e ∧ e ≤ p) (hc : 0 ≤ c) :
    0 ≤ a*p-e+2*n-3*p-2*a+c := by
  by_cases h : p=0
  · subst p
    omega
  have h1 : p=1 := by omega
  subst p
  omega

theorem multiple_three (H : ℤ) (h : -2 ≤ H) (hm : H%3=0) : 0 ≤ H := by omega

-- The old h>=m+1 shortcut cannot be used after adding near rows.
theorem two_column_upper (h a v : ℤ) (hh : 3 ≤ h) (ha : 0 ≤ a)
    (hv : 3*v ≤ h-a+5) : v ≤ h := by omega

public theorem near_gap_bounds (f j s b D : ℤ) (hf : 4 ≤ f)
    (hs : 1 ≤ s) (hj : 3*s ≤ j) (hjf : j ≤ f) (hb : 0 ≤ b)
    (hD : 3*f+(j-1)*s-j ≤ D)
    (hDb : 0 < b → 3*f+(j-1)*s+(2*j-1)*b-2*j ≤ D) :
    3*f-1 ≤ D ∧ s+3*b+8 ≤ D := by
  have hmul := mul_nonneg (show 0 ≤ j-1 by omega) (show 0 ≤ s-1 by omega)
  have hbase : 3*f-1 ≤ D := by nlinarith
  refine ⟨hbase, ?_⟩
  by_cases h0 : b=0
  · omega
  have hh := hDb (by omega)
  have hm1 := mul_nonneg (show 0 ≤ 2*j-4 by omega) (show 0 ≤ b-1 by omega)
  have hm2 := mul_nonneg (show 0 ≤ j-2 by omega) (show 0 ≤ s-1 by omega)
  nlinarith

theorem total_U_guard (h r0 f q U : ℤ) (hf : 4 ≤ f) (hh : 3*f ≤ h)
    (hr : 3*f-1 ≤ h-r0) (hq : 6*q ≤ h-3*f+6) (hU : U ≤ q) :
    3*U ≤ 2*h-r0-3 := by omega

theorem near_ratio_guard (m l h r u : ℤ) (hh : 9*l+3 ≤ h)
    (hl : 0 ≤ l) (hr : h+r=3*m+2) (hu : u ≤ r) : u < 3*(m-l) := by omega

theorem marked_lower (h r0 a unear badj e s b : ℤ)
    (ha : a-unear ≤ r0) (hb : badj+3*e ≤ s+3*b)
    (hh : s+3*b+8 ≤ h-r0) :
    2*a-h+8+3*e ≤ a-badj+unear := by omega

theorem marked_upper_scaled (h r0 a unear k U : ℤ)
    (hk : 0 < k) (ha : a-unear ≤ r0) (hu : unear < 3*k)
    (hU : 3*U ≤ 2*h-r0-3) :
    0 ≤ k*(2*h-a+unear-3*U)-unear := by
  have hm := mul_nonneg (show 0 ≤ k by omega)
    (show 0 ≤ 2*h-a+unear-3*U-3 by omega)
  nlinarith

theorem negative_triple_slots (h r0 u f F q D j s : ℤ)
    (hh : 3*f ≤ h) (hf : 0 ≤ f) (hu : 0 ≤ u)
    (hr : 3*f-1 ≤ h-r0) (hq : q ≤ r0) (hj : j ≤ f) (hs : 1 ≤ s)
    (hD : h+r0+u-f-j+3*s-1 ≤ D) (hF : F ≤ h+r0+u-2*f-1) :
    F ≤ 3*(D-q) := by omega

theorem low_resource (h r f j L N : ℤ) (hf : 4 ≤ f)
    (hh : 3*f ≤ h) (hr : 6 ≤ r) (hj : j ≤ f)
    (hN : N=h+r-f) (hL : 6*L ≤ h-3*f+6) :
    0 ≤ N-3*L-7 ∧ 0 ≤ 3*N-2*j-9*L-13 := by omega

def lineCell (a s : ℤ) : ℤ :=
  if s=0 then (if a=1 then 2 else if a=2 then 1 else 0)
  else if s=1 then (if a=0 then 2 else if a=2 then 1 else 0)
  else 0

def baseCell (a : ℤ) : ℤ := if a=1 then 2 else if a=2 then 1 else 0
def crossing (a r c : ℤ) : ℤ :=
  if (a=1 ∧ 1≤r ∧ 1≤c) ∨ (a=2 ∧ r=2 ∧ c=2) then 1 else 0
@[expose] public def normalized (a r c : ℤ) : ℤ :=
  if a=0 then 2*(if r=1 then 1 else 0)+2*(if c=1 then 1 else 0)
  else if a=1 then (if 1≤r ∧ 1≤c then 1 else 0)+2*(if r=0 ∧ c=0 then 1 else 0)
  else 2*(if r=2 ∧ c=2 then 1 else 0)+(if r≤1 ∧ c≤1 then 1 else 0)

theorem normalized_identity (a r c : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 2) (hr : 0 ≤ r ∧ r ≤ 2) (hc : 0 ≤ c ∧ c ≤ 2) :
    lineCell a r + lineCell a c - baseCell a + 3*crossing a r c =
      normalized a r c := by
  have aa : a=0 ∨ a=1 ∨ a=2 := by omega
  have rr : r=0 ∨ r=1 ∨ r=2 := by omega
  have cc : c=0 ∨ c=1 ∨ c=2 := by omega
  rcases aa with hA | hA | hA <;> rcases rr with hR | hR | hR <;>
    rcases cc with hC | hC | hC <;> simp [hA,hR,hC,lineCell,baseCell,crossing,normalized] <;> omega


end MyersonSupportLowerReserve

namespace MyersonSupportConcreteReserve
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge

public abbrev V (n : ℕ) := Bool ⊕ (Fin 4 × Fin n)
public abbrev E (n : ℕ) := (Fin 4 × Fin n) ⊕ ((Fin n × Fin n) ⊕ Unit)
@[expose] public def source {n : ℕ} : V n := Sum.inl true
@[expose] public def sink {n : ℕ} : V n := Sum.inl false
@[expose] public def node {n : ℕ} (a : Fin 4) (i : Fin n) : V n := Sum.inr (a,i)
@[expose] public def edge {n : ℕ} (a : Fin 4) (i : Fin n) : E n := Sum.inl (a,i)
@[expose] public def cell {n : ℕ} (i j : Fin n) : E n := Sum.inr (Sum.inl (i,j))
@[expose] public def ret {n : ℕ} : E n := Sum.inr (Sum.inr ())
variable {n : ℕ}
@[expose] public def rows (A : ix n → ix n → ℤ) (a : Fin 4) (i : Fin n) : ix n → ℤ :=
  if a.val < 2 then A i else fun j => A j i
@[expose] public def src (A : ix n → ix n → ℤ) : E n → V n
  | .inl (a,i) => if a=0 then source else if a=1 then node 0 i else if a=2 then node 2 i else node 3 i
  | .inr (.inl (i,j)) => if A i j=2 then node 1 i else node 0 i
  | .inr (.inr _) => sink
@[expose] public def dst (A : ix n → ix n → ℤ) : E n → V n
  | .inl (a,i) => if a=0 then node 0 i else if a=1 then node 1 i else if a=2 then node 3 i else sink
  | .inr (.inl (i,j)) => if A i j=2 then node 2 j else node 3 j
  | .inr (.inr _) => source
@[expose] public def loZ (A : ix n → ix n → ℤ) : E n → ℤ
  | .inl (a,i) => if a=0 ∨ a=3 then t (rows A a i) else 0
  | .inr _ => 0
@[expose] public def D (A : ix n → ix n → ℤ) : ℤ := ∑ i, t (A i)
@[expose] public def hiZ (A : ix n → ix n → ℤ) (m : ℕ) : E n → ℤ
  | .inl (a,i) => if a=0 ∨ a=3 then t (rows A a i)+k (zcount (rows A a i))
    else 2*(m:ℤ)-t (rows A a i)-k (zcount (rows A a i))
  | .inr (.inl (i,j)) => I (A i j≠0)
  | .inr (.inr _) => D A+D (trans A)

public theorem sum_edges (f : E n → ℤ) :
    (∑ e, f e)=(∑ i, f (edge 0 i))+(∑ i, f (edge 1 i))+
       (∑ i, f (edge 2 i))+(∑ i, f (edge 3 i))+
       (∑ i, ∑ j, f (cell i j))+f ret := by
  have h4 : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  simp [E,edge,cell,ret,Fintype.sum_sum_type,Fintype.sum_prod_type,h4]
  ring

public theorem line_nonneg (v : ix n → ℤ) (m : ℕ) (hn : (n:ℤ)=3*(m:ℤ)+2)
    (hv : ∀ j, 0≤v j ∧ v j≤2) (hres : (∑ j,v j)%3=0) (hne : ∃ j,v j≠0) :
    0≤t v ∧ 0≤k (zcount v) ∧ 0≤2*(m:ℤ)-t v-k (zcount v) := by
  let a := cnt v 1
  let b := cnt v 2
  let z := cnt v 0
  have hsum := cnt_sum v hv
  have hbase : (∑ j, base (v j))=2*a+b := by
    unfold a b cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h : v j=0 ∨ v j=1 ∨ v j=2 := by have := hv j; omega
    rcases h with h|h|h <;> simp [base,I,h]
  have hval : (∑ j,v j)=a+2*b := by
    unfold a b cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h : v j=0 ∨ v j=1 ∨ v j=2 := by have := hv j; omega
    rcases h with h|h|h <;> simp [I,h]
  have h := line_budget v (m:ℤ) hn hv hres hne
  have ha : 0≤a := cnt_nn v 1
  have hb : 0≤b := cnt_nn v 2
  have hz : 0≤z := cnt_nn v 0
  have hpos : 0<a+b := by omega
  have hcap := MyersonSupportLowerReserve.line_caps a b z (m:ℤ) ha hb hz (by omega) hpos (by omega)
  change 0≤((∑ j,base (v j))-3)/3 ∧ 0≤k z ∧ 0≤2*(m:ℤ)-((∑ j,base (v j))-3)/3-k z
  rw [hbase]
  have hk := (k_w z hz).1
  have he : k z=MyersonSupportLowerReserve.reserve z := rfl
  rw [he]
  omega

-- These two assertions are the only numerical capacity premises needed below.
@[expose] public def Good (A : ix n → ix n → ℤ) (m : ℕ) : Prop :=
  (∀ i j, 0≤A i j ∧ A i j≤2) ∧
  (∀ i, 0≤t (A i) ∧ 0≤k (zcount (A i)) ∧ 0≤2*(m:ℤ)-t (A i)-k (zcount (A i))) ∧
  (∀ j, 0≤t (fun i => A i j) ∧ 0≤k (zcount (fun i => A i j)) ∧
    0≤2*(m:ℤ)-t (fun i => A i j)-k (zcount (fun i => A i j)))

public theorem good_of_margins (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hR : ∀ i, (∑ j,A i j)%3=0) (hC : ∀ j, (∑ i,A i j)%3=0)
    (hRn : ∀ i, ∃ j,A i j≠0) (hCn : ∀ j, ∃ i,A i j≠0) : Good A m :=
  ⟨hA,fun i => line_nonneg (A i) m hn (hA i) (hR i) (hRn i),
    fun j => line_nonneg (fun i => A i j) m hn (fun i => hA i j) (hC j) (hCn j)⟩

public theorem caps_valid (A : ix n → ix n → ℤ) (m : ℕ) (h : Good A m) (e : E n) :
    0≤loZ A e ∧ loZ A e≤hiZ A m e := by
  rcases e with ⟨a,i⟩ | (⟨i,j⟩ | u)
  · have hr := h.2.1 i
    have hc := h.2.2 i
    have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    rcases ha with h0|h0|h0|h0 <;> subst a <;> norm_num [loZ,hiZ,rows] <;> omega
  · simp [loZ,hiZ,(ind_bounds (A i j≠0)).1]
  · have h1 : 0≤D A := sum_nonneg (fun i _ => (h.2.1 i).1)
    have h2 : 0≤D (trans A) := sum_nonneg (fun i _ => (h.2.2 i).1)
    simp [loZ,hiZ]; omega

@[expose] public def Net (A : ix n → ix n → ℤ) (m : ℕ) (x : E n → ℤ) : Prop :=
  (∀ e, loZ A e≤x e ∧ x e≤hiZ A m e) ∧
  ∀ v, balance (src A) (dst A) x v=0

public theorem network_or_bad_cut (A : ix n → ix n → ℤ) (m : ℕ) (h : Good A m) :
    (∃ x, Net A m x) ∨
    ∃ S : Finset (V n), inCut (src A) (dst A) (hiZ A m) S <
       outCut (src A) (dst A) (loZ A) S := by
  classical
  let lo (e : E n) := (loZ A e).toNat
  let hi (e : E n) := (hiZ A m e).toNat
  have hlo (e : E n) : (lo e:ℤ)=loZ A e := Int.toNat_of_nonneg (caps_valid A m h e).1
  have hhi (e : E n) : (hi e:ℤ)=hiZ A m e := Int.toNat_of_nonneg (by have := caps_valid A m h e; omega)
  have hle (e : E n) : lo e≤hi e := by have hh := caps_valid A m h e; have := hlo e; have := hhi e; omega
  by_cases hh : ∀ S : Finset (V n), outCut (src A) (dst A) (loZ A) S ≤ inCut (src A) (dst A) (hiZ A m) S
  · left
    have hc (S : Finset (V n)) : -(∑ v∈S, (0:ℤ))+outCut (src A) (dst A) (fun e => (lo e:ℤ)) S ≤
        inCut (src A) (dst A) (fun e => (hi e:ℤ)) S := by simpa only [sum_const_zero,neg_zero,zero_add,hlo,hhi] using hh S
    obtain ⟨x,hx,hb⟩ := bounded_flow_of_cuts (src A) (dst A) lo hi (fun _ => 0) hle (by simp) hc
    exact ⟨x,fun e => by simpa only [hlo,hhi] using hx e,hb⟩
  · right
    push_neg at hh
    exact hh

end MyersonSupportConcreteReserve

namespace MyersonSupportConcreteReserve
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge
variable {n : ℕ}

theorem pick_row (p : Fin n → Fin n → Prop) [DecidableRel p] (f : Fin n → Fin n → ℤ) (i : Fin n) :
    (∑ a, ∑ b, if p a b ∧ a=i then f a b else 0)=∑ b, if p i b then f i b else 0 := by
  have he (a : Fin n) : (∑ b, if p a b ∧ a=i then f a b else 0)=
      if a=i then (∑ b, if p a b then f a b else 0) else 0 := by
    by_cases h : a=i <;> simp [h]
  simp_rw [he]
  simp

public theorem pick_col (p : Fin n → Fin n → Prop) [DecidableRel p] (f : Fin n → Fin n → ℤ) (j : Fin n) :
    (∑ a, ∑ b, if p a b ∧ b=j then f a b else 0)=∑ a, if p a j then f a j else 0 := by
  rw [sum_comm]
  exact pick_row (fun b a => p a b) (fun b a => f a b) j

public theorem row0_balance (A : ix n → ix n → ℤ) (x : E n → ℤ) (i : Fin n) :
    balance (src A) (dst A) x (node 0 i) =
      x (edge 1 i)+(∑ j, if A i j=2 then 0 else x (cell i j))-x (edge 0 i) := by
  classical
  have hp := pick_row (fun a b => A a b≠2) (fun a b => x (cell a b)) i
  unfold cell at hp
  unfold balance
  rw [sum_edges,sum_edges]
  simp [src,dst,node,source,sink,edge,cell,ret,ite_eq_iff]
  rw [hp]
  simp only [ite_not]
  all_goals ring


public theorem row1_balance (A : ix n → ix n → ℤ) (x : E n → ℤ) (i : Fin n) :
    balance (src A) (dst A) x (node 1 i) =
      (∑ j, if A i j=2 then x (cell i j) else 0)-x (edge 1 i) := by
  classical
  have hp := pick_row (fun a b => A a b=2) (fun a b => x (cell a b)) i
  unfold cell at hp
  unfold balance
  rw [sum_edges,sum_edges]
  simp [src,dst,node,source,sink,edge,cell,ret,ite_eq_iff]
  rw [hp]
  try rfl
  all_goals ring


public theorem col2_balance (A : ix n → ix n → ℤ) (x : E n → ℤ) (j : Fin n) :
    balance (src A) (dst A) x (node 2 j) =
      x (edge 2 j)-(∑ i, if A i j=2 then x (cell i j) else 0) := by
  classical
  have hp := pick_col (fun a b => A a b=2) (fun a b => x (cell a b)) j
  unfold cell at hp
  unfold balance
  rw [sum_edges,sum_edges]
  simp [src,dst,node,source,sink,edge,cell,ret,ite_eq_iff]
  rw [hp]
  try rfl
  all_goals ring


public theorem col3_balance (A : ix n → ix n → ℤ) (x : E n → ℤ) (j : Fin n) :
    balance (src A) (dst A) x (node 3 j) =
      x (edge 3 j)-x (edge 2 j)-(∑ i, if A i j=2 then 0 else x (cell i j)) := by
  classical
  have hp := pick_col (fun a b => A a b≠2) (fun a b => x (cell a b)) j
  unfold cell at hp
  unfold balance
  rw [sum_edges,sum_edges]
  simp [src,dst,node,source,sink,edge,cell,ret,ite_eq_iff]
  rw [hp]
  simp only [ite_not]
  all_goals ring


public theorem target_eq_t (v : ix n → ℤ) (m : ℕ) (hv : ∀ i, 0≤v i ∧ v i≤2) :
    target v (2*m) (2*m+3)=t v := by
  have he : (∑ i, mass (v i))=∑ i, base (v i) := by
    apply sum_congr rfl
    intro i _
    have h : v i=0 ∨ v i=1 ∨ v i=2 := by have := hv i; omega
    rcases h with h|h|h <;> norm_num [mass,base,h]
  unfold target t
  push_cast
  rw [he]
  congr 1
  ring

public theorem network_to_signed (A : ix n → ix n → ℤ) (m : ℕ)
    (h : Good A m) (hR : ∀ i, (∑ j,A i j)%3=0) (hC : ∀ j, (∑ i,A i j)%3=0)
    (x : E n → ℤ) (hx : Net A m x) :
    ∃ L R : List (Equiv.Perm (ix n)), L.length=2*m ∧ R.length=2*m+3 ∧
      ∀ i j, (MyersonSupport.countEntry L i j-MyersonSupport.countEntry R i j)%3=A i j := by
  let X (i j : ix n) := x (cell i j)
  have hb (i j : ix n) : Bit (A i j) (X i j) := by
    have hh := hx.1 (cell i j)
    change 0≤X i j ∧ X i j≤I (A i j≠0) at hh
    by_cases h0 : A i j=0 <;> simp [I,h0] at hh <;> unfold Bit <;> omega
  have hrow (i : ix n) : (∑ j, X i j)=x (edge 0 i) ∧
      (∑ j, two (A i j) (X i j))=x (edge 1 i) := by
    have h0 := hx.2 (node 0 i)
    have h1 := hx.2 (node 1 i)
    rw [row0_balance] at h0
    rw [row1_balance] at h1
    have he : (∑ j, (if A i j=2 then 0 else X i j))+(∑ j, two (A i j) (X i j))=∑ j,X i j := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases h : A i j=2 <;> simp [two,h]
    change x (edge 1 i)+(∑ j, if A i j=2 then 0 else X i j)-x (edge 0 i)=0 at h0
    change (∑ j, two (A i j) (X i j))-x (edge 1 i)=0 at h1
    omega
  have hcol (j : ix n) : (∑ i, X i j)=x (edge 3 j) ∧
      (∑ i, two (A i j) (X i j))=x (edge 2 j) := by
    have h0 := hx.2 (node 3 j)
    have h1 := hx.2 (node 2 j)
    rw [col3_balance] at h0
    rw [col2_balance] at h1
    have he : (∑ i, (if A i j=2 then 0 else X i j))+(∑ i, two (A i j) (X i j))=∑ i,X i j := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : A i j=2 <;> simp [two,h]
    change x (edge 3 j)-x (edge 2 j)-(∑ i, if A i j=2 then 0 else X i j)=0 at h0
    change x (edge 2 j)-(∑ i, two (A i j) (X i j))=0 at h1
    omega
  apply reserve_to_signed A X (fun i => k (zcount (A i))) (fun j => k (zcount (fun i => A i j))) (2*m) (2*m+3) h.1
  · intro i
    rw [hR i]; push_cast; omega
  · intro j
    rw [hC j]; push_cast; omega
  · exact hb
  · intro i
    unfold ReserveLine
    rw [target_eq_t (A i) m (h.1 i),(hrow i).1,(hrow i).2]
    have h0 := hx.1 (edge 0 i)
    have h1 := hx.1 (edge 1 i)
    norm_num [edge,loZ,hiZ,rows] at h0 h1
    unfold edge
    push_cast
    omega
  · intro j
    unfold ReserveLine
    rw [target_eq_t (fun i => A i j) m (fun i => h.1 i j),(hcol j).1,(hcol j).2]
    have h0 := hx.1 (edge 3 j)
    have h1 := hx.1 (edge 2 j)
    norm_num [edge,loZ,hiZ,rows] at h0 h1
    unfold edge
    push_cast
    omega

end MyersonSupportConcreteReserve

namespace MyersonSupportConcreteReserve
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge
variable {n : ℕ}

@[expose] public def delta (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n)) (e : E n) : ℤ :=
  (if src A e∉S ∧ dst A e∈S then hiZ A m e else 0)-
  (if src A e∈S ∧ dst A e∉S then loZ A e else 0)

@[expose] public def inside (S : Finset (V n)) (a : Fin 4) (i : Fin n) : Bool := decide (node a i∈S)
@[expose] public def outside (S : Finset (V n)) (a : Fin 4) (i : Fin n) : Bool := decide (node a i∉S)

public theorem delta_sum (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n)) :
    (∑ e, delta A m S e)=inCut (src A) (dst A) (hiZ A m) S-outCut (src A) (dst A) (loZ A) S := by
  unfold delta inCut outCut
  rw [sum_sub_distrib]

public theorem cut_both_inside (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hs : source∈S) (ht : sink∈S) :
    (∑ e, delta A m S e) =
    graphCut A (m:ℤ) (outside S 0) (outside S 1) (outside S 3) (outside S 2)-D A := by
  classical
  have hr (i : ix n) : delta A m S (edge 0 i)+delta A m S (edge 1 i)=
      graphRowCost (m:ℤ) (A i) (outside S 0 i) (outside S 1 i)-t (A i) := by
    by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,edge,rows,hs,h0,h1,graphRowCost,outside,I] <;> ring
  have hc (j : ix n) : delta A m S (edge 2 j)+delta A m S (edge 3 j)=
      graphColCost (m:ℤ) (fun i => A i j) (outside S 3 j) (outside S 2 j) := by
    by_cases h0 : node 3 j∈S <;> by_cases h1 : node 2 j∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,edge,rows,ht,h0,h1,graphColCost,outside,I] <;> ring
  have hx (i j : ix n) : delta A m S (cell i j)=graphCellCost (A i j)
       (outside S 0 i) (outside S 1 i) (outside S 3 j) (outside S 2 j) := by
    have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := hA i j; omega
    rcases h with h|h|h <;>
      by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      by_cases h2 : node 3 j∈S <;> by_cases h3 : node 2 j∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,cell,graphCellCost,outside,I,h,h0,h1,h2,h3]
  have hret : delta A m S ret=0 := by simp [delta,src,dst,loZ,hiZ,ret,hs,ht]
  rw [sum_edges,hret]
  unfold graphCut D
  have hrr : (∑ i, (delta A m S (edge 0 i)+delta A m S (edge 1 i))) =
      ∑ i, (graphRowCost (m:ℤ) (A i) (outside S 0 i) (outside S 1 i)-t (A i)) :=
    sum_congr rfl (fun i _ => hr i)
  have hcc : (∑ j, (delta A m S (edge 2 j)+delta A m S (edge 3 j))) =
      ∑ j, graphColCost (m:ℤ) (fun i => A i j) (outside S 3 j) (outside S 2 j) :=
    sum_congr rfl (fun j _ => hc j)
  simp only [sum_add_distrib,sum_sub_distrib] at hrr hcc
  simp only [hx]
  linarith

public theorem cut_both_outside (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hs : source∉S) (ht : sink∉S) :
    (∑ e, delta A m S e) =
    graphCut (trans A) (m:ℤ) (inside S 3) (inside S 2) (inside S 0) (inside S 1)-D (trans A) := by
  classical
  have hr (i : ix n) : delta A m S (edge 0 i)+delta A m S (edge 1 i)=
      graphColCost (m:ℤ) (A i) (inside S 0 i) (inside S 1 i) := by
    by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,edge,rows,hs,h0,h1,graphColCost,inside,I] <;> ring
  have hc (j : ix n) : delta A m S (edge 2 j)+delta A m S (edge 3 j)=
      graphRowCost (m:ℤ) (fun i => A i j) (inside S 3 j) (inside S 2 j)-t (fun i => A i j) := by
    by_cases h0 : node 3 j∈S <;> by_cases h1 : node 2 j∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,edge,rows,ht,h0,h1,graphRowCost,inside,I] <;> ring
  have hx (i j : ix n) : delta A m S (cell i j)=graphCellCost (A i j)
       (inside S 3 j) (inside S 2 j) (inside S 0 i) (inside S 1 i) := by
    have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := hA i j; omega
    rcases h with h|h|h <;>
      by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      by_cases h2 : node 3 j∈S <;> by_cases h3 : node 2 j∈S <;>
      norm_num [delta,src,dst,loZ,hiZ,cell,graphCellCost,inside,I,h,h0,h1,h2,h3]
  have hret : delta A m S ret=0 := by simp [delta,src,dst,loZ,hiZ,ret,hs,ht]
  have hrr : (∑ i, (delta A m S (edge 0 i)+delta A m S (edge 1 i))) =
      ∑ i, graphColCost (m:ℤ) (A i) (inside S 0 i) (inside S 1 i) :=
    sum_congr rfl (fun i _ => hr i)
  have hcc : (∑ j, (delta A m S (edge 2 j)+delta A m S (edge 3 j))) =
      ∑ j, (graphRowCost (m:ℤ) (fun i => A i j) (inside S 3 j) (inside S 2 j)-t (fun i => A i j)) :=
    sum_congr rfl (fun j _ => hc j)
  rw [sum_add_distrib] at hrr
  rw [sum_add_distrib,sum_sub_distrib] at hcc
  rw [sum_edges,hret]
  unfold graphCut D MyersonSupportReserveCut.trans
  simp only [hx]
  rw [sum_comm (f:=fun i j => graphCellCost (A i j) (inside S 3 j) (inside S 2 j) (inside S 0 i) (inside S 1 i))]
  linarith

public theorem mixed_cut_nonneg (A : ix n → ix n → ℤ) (m : ℕ) (h : Good A m) (S : Finset (V n))
    (hmix : (source∈S ∧ sink∉S) ∨ (source∉S ∧ sink∈S)) :
    outCut (src A) (dst A) (loZ A) S ≤ inCut (src A) (dst A) (hiZ A m) S := by
  classical
  have hhi (e : E n) : 0≤hiZ A m e := by have := caps_valid A m h e; omega
  have hlo (e : E n) : 0≤loZ A e := (caps_valid A m h e).1
  rcases hmix with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · have hbound : outCut (src A) (dst A) (loZ A) S ≤ ∑ e, loZ A e := by
      unfold outCut
      apply sum_le_sum
      intro e _
      split <;> simp [hlo e]
    have htotal : (∑ e, loZ A e)=D A+D (trans A) := by
      rw [sum_edges]
      simp [loZ,rows,edge,cell,ret,D]
      rfl
    have hret : hiZ A m ret ≤ inCut (src A) (dst A) (hiZ A m) S := by
      unfold inCut
      have hh := single_le_sum (s:=univ) (f:=fun e => if src A e∉S ∧ dst A e∈S then hiZ A m e else 0)
        (fun e _ => by split <;> simp [hhi e]) (mem_univ ret)
      simpa [src,dst,ret,hs,ht] using hh
    change D A+D (trans A) ≤ _ at hret
    omega
  · have hz : outCut (src A) (dst A) (loZ A) S=0 := by
      unfold outCut
      rw [sum_edges]
      simp [src,dst,loZ,edge,cell,ret,hs,ht]
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      split <;> split <;> rfl
    rw [hz]
    exact sum_nonneg (fun e _ => by split <;> simp [hhi e])

theorem bad_cut_to_weak (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hsize : 8≤(n:ℤ))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hR : ∀ i, (∑ j,A i j)%3=0) (hC : ∀ j, (∑ i,A i j)%3=0)
    (hRn : ∀ i, ∃ j,A i j≠0) (hCn : ∀ j, ∃ i,A i j≠0)
    (S : Finset (V n))
    (hb : inCut (src A) (dst A) (hiZ A m) S < outCut (src A) (dst A) (loZ A) S) :
    (∃ r c, WeakCert A r c) ∨ (∃ r c, WeakCert (trans A) r c) := by
  classical
  have hg := good_of_margins A m hn hA hR hC hRn hCn
  have hd := delta_sum A m S
  by_cases hs : source∈S
  · by_cases ht : sink∈S
    · have he := cut_both_inside A m S hA hs ht
      have hneg : graphCut A (m:ℤ) (outside S 0) (outside S 1) (outside S 3) (outside S 2)<D A := by omega
      rcases weakCert_of_graph_cut A (m:ℤ) _ _ _ _ hn hsize hA hR hC hRn hCn hneg with h|h
      · exact Or.inl ⟨_,_,h⟩
      · exact Or.inr ⟨_,_,h⟩
    · have hh := mixed_cut_nonneg A m hg S (Or.inl ⟨hs,ht⟩)
      omega
  · by_cases ht : sink∈S
    · have hh := mixed_cut_nonneg A m hg S (Or.inr ⟨hs,ht⟩)
      omega
    · have he := cut_both_outside A m S hA hs ht
      have hneg : graphCut (trans A) (m:ℤ) (inside S 3) (inside S 2) (inside S 0) (inside S 1)<D (trans A) := by omega
      rcases weakCert_of_graph_cut (trans A) (m:ℤ) _ _ _ _ hn hsize (fun i j => hA j i) hC hR hCn hRn hneg with h|h
      · exact Or.inr ⟨_,_,h⟩
      · exact Or.inl ⟨_,_,h⟩

@[expose] public def Signed (A : ix n → ix n → ℤ) (P Q : ℕ) : Prop :=
  ∃ L R : List (Equiv.Perm (ix n)), L.length=P ∧ R.length=Q ∧
    ∀ i j, (MyersonSupport.countEntry L i j-MyersonSupport.countEntry R i j)%3=A i j

theorem signed_or_weak (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hsize : 8≤(n:ℤ))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hR : ∀ i, (∑ j,A i j)%3=0) (hC : ∀ j, (∑ i,A i j)%3=0)
    (hRn : ∀ i, ∃ j,A i j≠0) (hCn : ∀ j, ∃ i,A i j≠0) :
    Signed A (2*m) (2*m+3) ∨ (∃ r c, WeakCert A r c) ∨ (∃ r c, WeakCert (trans A) r c) := by
  have hg := good_of_margins A m hn hA hR hC hRn hCn
  rcases network_or_bad_cut A m hg with ⟨x,hx⟩|⟨S,hS⟩
  · exact Or.inl (network_to_signed A m hg hR hC x hx)
  · exact Or.inr (bad_cut_to_weak A m hn hsize hA hR hC hRn hCn S hS)

end MyersonSupportConcreteReserve

namespace MyersonSupportConcreteReserve
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge
variable {n : ℕ}

theorem opp_margins (v : ix n → ℤ) (hv : ∀ j, 0≤v j ∧ v j≤2)
    (h : (∑ j,v j)%3=0) : (∑ j, (-v j)%3)%3=0 := by
  have he (j : ix n) : v j+(-v j)%3=3*I (v j≠0) := by
    have hj := hv j
    have hh : v j=0 ∨ v j=1 ∨ v j=2 := by omega
    rcases hh with hj|hj|hj <;> norm_num [I,hj]
  have hsum : (∑ j, v j)+(∑ j, (-v j)%3)=3*∑ j,I (v j≠0) := by
    rw [←sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun j _ => he j)
  omega

theorem signed_opp_swap (A : ix n → ix n → ℤ) (P Q : ℕ)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2) (h : Signed (opp A) P Q) :
    Signed A Q P := by
  obtain ⟨L,R,hL,hR,hres⟩ := h
  refine ⟨R,L,hR,hL,fun i j => ?_⟩
  have hh := hres i j
  have ha := hA i j
  unfold opp at hh
  omega

def NestedPair (A : ix n → ix n → ℤ) : Prop :=
  ∃ r c u v, WeakCert A r c ∧ WeakCert (MyersonSupportReserveCut.trans (opp A)) u v ∧
    (((∀ j, u j≠0 ∧ repeated (MyersonSupportReserveCut.trans (opp A) j) v → c j=2) ∧
      (∀ i, r i≠0 ∧ repeated (A i) c → v i≠2)) ∨
    ((∀ j, u j≠0 ∧ repeated (MyersonSupportReserveCut.trans (opp A) j) v → c j≠2) ∧
      (∀ i, r i≠0 ∧ repeated (A i) c → v i=2)))

theorem nested_of_weak_pair (A : ix n → ix n → ℤ) (r c u v : ix n → ℤ)
    (h1 : WeakCert A r c) (h2 : WeakCert (MyersonSupportReserveCut.trans (opp A)) u v) :
    NestedPair A := ⟨r,c,u,v,h1,h2,opposite_axis_nesting A r c u v h1 h2⟩

theorem signed_or_nested (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hsize : 8≤(n:ℤ))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hR : ∀ i, (∑ j,A i j)%3=0) (hC : ∀ j, (∑ i,A i j)%3=0)
    (hRn : ∀ i, ∃ j,A i j≠0) (hCn : ∀ j, ∃ i,A i j≠0) :
    Signed A (2*m) (2*m+3) ∨ Signed A (2*m+3) (2*m) ∨
    NestedPair A ∨ NestedPair (MyersonSupportReserveCut.trans A) := by
  have hB : ∀ i j, 0≤opp A i j ∧ opp A i j≤2 := by
    intro i j
    unfold opp
    omega
  have hBR : ∀ i, (∑ j, opp A i j)%3=0 := fun i => opp_margins (A i) (hA i) (hR i)
  have hBC : ∀ j, (∑ i, opp A i j)%3=0 := fun j => opp_margins (fun i => A i j) (fun i => hA i j) (hC j)
  have hBRn : ∀ i, ∃ j, opp A i j≠0 := by
    intro i
    obtain ⟨j,hj⟩ := hRn i
    exact ⟨j,fun hh => hj ((opp_zero_iff A i j (hA i j)).1 hh)⟩
  have hBCn : ∀ j, ∃ i, opp A i j≠0 := by
    intro j
    obtain ⟨i,hi⟩ := hCn j
    exact ⟨i,fun hh => hi ((opp_zero_iff A i j (hA i j)).1 hh)⟩
  rcases signed_or_weak A m hn hsize hA hR hC hRn hCn with h|h|h
  · exact Or.inl h
  · obtain ⟨r,c,h1⟩ := h
    rcases signed_or_weak (opp A) m hn hsize hB hBR hBC hBRn hBCn with h|h|h
    · exact Or.inr (Or.inl (signed_opp_swap A _ _ hA h))
    · obtain ⟨u,v,h2⟩ := h
      exact False.elim (same_axis_weak_impossible A r c u v hA (by omega) h1 h2)
    · obtain ⟨u,v,h2⟩ := h
      exact Or.inr (Or.inr (Or.inl (nested_of_weak_pair A r c u v h1 h2)))
  · obtain ⟨r,c,h1⟩ := h
    rcases signed_or_weak (opp A) m hn hsize hB hBR hBC hBRn hBCn with h|h|h
    · exact Or.inr (Or.inl (signed_opp_swap A _ _ hA h))
    · obtain ⟨u,v,h2⟩ := h
      exact Or.inr (Or.inr (Or.inr (nested_of_weak_pair (MyersonSupportReserveCut.trans A) r c u v h1 h2)))
    · obtain ⟨u,v,h2⟩ := h
      exact False.elim (same_axis_weak_impossible (MyersonSupportReserveCut.trans A) r c u v (fun i j => hA j i) (by omega) h1 h2)

end MyersonSupportConcreteReserve

namespace MyersonSupportFixedFactor
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve

-- All lower and upper bounds are fixed integers. The witness is scaled
-- by a positive common denominator, not rounded independently per line.
public theorem scaled_circulation {E0 V0 : Type*} [Fintype E0] [Fintype V0] [DecidableEq V0]
    (src dst : E0 → V0) (lo hi x : E0 → ℤ) (s : ℤ) (hs : 0<s)
    (hl : ∀ e, 0≤lo e) (hx : ∀ e, s*lo e≤x e ∧ x e≤s*hi e)
    (hb : ∀ v, balance src dst x v=0) :
    ∃ y : E0 → ℤ, (∀ e, lo e≤y e ∧ y e≤hi e) ∧ ∀ v, balance src dst y v=0 := by
  classical
  have hle (e : E0) : lo e≤hi e := by
    have hh := hx e
    by_contra h
    have hm := mul_pos hs (show 0<lo e-hi e by omega)
    nlinarith
  let L (e : E0) := (lo e).toNat
  let H (e : E0) := (hi e).toNat
  have hL (e : E0) : (L e:ℤ)=lo e := Int.toNat_of_nonneg (hl e)
  have hH (e : E0) : (H e:ℤ)=hi e := Int.toNat_of_nonneg ((hl e).trans (hle e))
  have hLH (e : E0) : L e≤H e := by have := hL e; have := hH e; have := hle e; omega
  have hcut (S : Finset V0) : -(∑ v∈S, (0:ℤ))+outCut src dst (fun e => (L e:ℤ)) S
      ≤ inCut src dst (fun e => (H e:ℤ)) S := by
    have hbal := balance_cut src dst x S
    simp only [hb,sum_const_zero] at hbal
    have h1 : s*outCut src dst lo S ≤ outCut src dst x S := by
      unfold outCut
      rw [mul_sum]
      apply sum_le_sum
      intro e _
      by_cases he : src e∈S ∧ dst e∉S <;> simp [he,(hx e).1]
    have h2 : inCut src dst x S ≤ s*inCut src dst hi S := by
      unfold inCut
      rw [mul_sum]
      apply sum_le_sum
      intro e _
      by_cases he : src e∉S ∧ dst e∈S <;> simp [he,(hx e).2]
    simp only [sum_const_zero,neg_zero,zero_add,hL,hH]
    change outCut src dst lo S ≤ inCut src dst hi S
    by_contra h
    have hm := mul_pos hs (show 0<outCut src dst lo S-inCut src dst hi S by omega)
    nlinarith
  obtain ⟨y,hy,hyb⟩ := bounded_flow_of_cuts src dst L H (fun _ => 0) hLH (by simp) hcut
  exact ⟨y,fun e => by simpa only [hL,hH] using hy e,hyb⟩

variable {n : ℕ}
def fixedLo (dr dc : Fin n → ℤ) : E n → ℤ
  | .inl (a,i) => if a=0 then dr i else if a=3 then dc i else 0
  | .inr _ => 0
def fixedHi (A : ix n → ix n → ℤ) (dr dc br bc : Fin n → ℤ) : E n → ℤ
  | .inl (a,i) => if a=0 then dr i else if a=1 then br i else if a=2 then bc i else dc i
  | .inr (.inl (i,j)) => I (A i j≠0)
  | .inr (.inr _) => ∑ i, dr i
@[expose] public def scaledWitness (A F : ix n → ix n → ℤ) : E n → ℤ
  | .inl (a,i) => if a=0 then ∑ j,F i j else if a=1 then ∑ j,two (A i j) (F i j)
      else if a=2 then ∑ j,two (A j i) (F j i) else ∑ j,F j i
  | .inr (.inl (i,j)) => F i j
  | .inr (.inr _) => ∑ i, ∑ j,F i j

public theorem scaledWitness_balance (A F : ix n → ix n → ℤ) (v : V n) :
    balance (MyersonSupportConcreteReserve.src A) (MyersonSupportConcreteReserve.dst A) (scaledWitness A F) v=0 := by
  classical
  rcases v with b|⟨a,i⟩
  · cases b
    · change balance (MyersonSupportConcreteReserve.src A) (MyersonSupportConcreteReserve.dst A) (scaledWitness A F) sink=0
      unfold balance
      rw [sum_edges,sum_edges]
      simp [src,dst,sink,source,node,edge,cell,ret,scaledWitness,ite_eq_iff]
      rw [sum_comm (f:=F)]
      ring
    · change balance (MyersonSupportConcreteReserve.src A) (MyersonSupportConcreteReserve.dst A) (scaledWitness A F) source=0
      unfold balance
      rw [sum_edges,sum_edges]
      simp [src,dst,sink,source,node,edge,cell,ret,scaledWitness,ite_eq_iff]
  · have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    rcases ha with h|h|h|h <;> subst a
    · change balance (MyersonSupportConcreteReserve.src A) (MyersonSupportConcreteReserve.dst A) (scaledWitness A F) (node 0 i)=0
      rw [row0_balance]
      norm_num [scaledWitness,edge,cell,two]
      have he : (∑ j, if A i j=2 then F i j else 0)+(∑ j, if A i j=2 then 0 else F i j)=∑ j,F i j := by
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro j _
        split <;> simp
      omega
    · change balance (MyersonSupportConcreteReserve.src A) (MyersonSupportConcreteReserve.dst A) (scaledWitness A F) (node 1 i)=0
      rw [row1_balance]
      norm_num [scaledWitness,edge,cell,two]
    · change balance (MyersonSupportConcreteReserve.src A) (MyersonSupportConcreteReserve.dst A) (scaledWitness A F) (node 2 i)=0
      rw [col2_balance]
      norm_num [scaledWitness,edge,cell,two]
    · change balance (MyersonSupportConcreteReserve.src A) (MyersonSupportConcreteReserve.dst A) (scaledWitness A F) (node 3 i)=0
      rw [col3_balance]
      norm_num [scaledWitness,edge,cell,two]
      have he : (∑ j, if A j i=2 then F j i else 0)+(∑ j, if A j i=2 then 0 else F j i)=∑ j,F j i := by
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro j _
        split <;> simp
      omega

public theorem factor_round_scaled (A F : ix n → ix n → ℤ) (s : ℤ) (hs : 0<s)
    (dr dc br bc : ix n → ℤ)
    (hf : ∀ i j, 0≤F i j ∧ F i j≤s ∧ (A i j=0 → F i j=0))
    (hr : ∀ i, (∑ j,F i j)=s*dr i ∧ (∑ j,two (A i j) (F i j))≤s*br i)
    (hc : ∀ j, (∑ i,F i j)=s*dc j ∧ (∑ i,two (A i j) (F i j))≤s*bc j) :
    ∃ X : ix n → ix n → ℤ, (∀ i j, Bit (A i j) (X i j)) ∧
      (∀ i, (∑ j,X i j)=dr i ∧ (∑ j,two (A i j) (X i j))≤br i) ∧
      (∀ j, (∑ i,X i j)=dc j ∧ (∑ i,two (A i j) (X i j))≤bc j) := by
  classical
  have hdr (i : ix n) : 0≤dr i := by
    have hh : 0≤∑ j,F i j := sum_nonneg (fun j _ => (hf i j).1)
    rw [(hr i).1] at hh
    by_contra h
    have := mul_pos hs (show 0< -dr i by omega)
    nlinarith
  have hdc (j : ix n) : 0≤dc j := by
    have hh : 0≤∑ i,F i j := sum_nonneg (fun i _ => (hf i j).1)
    rw [(hc j).1] at hh
    by_contra h
    have := mul_pos hs (show 0< -dc j by omega)
    nlinarith
  have hl (e : E n) : 0≤fixedLo dr dc e := by
    rcases e with ⟨a,i⟩|e
    · have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases ha with h|h|h|h <;> subst a <;> norm_num [fixedLo,hdr,hdc]
    · simp [fixedLo]
  have ht (i j : ix n) : 0≤two (A i j) (F i j) := by unfold two; split <;> simp [(hf i j).1]
  have hscaled (e : E n) : s*fixedLo dr dc e≤scaledWitness A F e ∧ scaledWitness A F e≤s*fixedHi A dr dc br bc e := by
    rcases e with ⟨a,i⟩|(⟨i,j⟩|u)
    · have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
      rcases ha with h|h|h|h <;> subst a
      · norm_num [fixedLo,fixedHi,scaledWitness,(hr i).1]
      · norm_num [fixedLo,fixedHi,scaledWitness]
        exact ⟨sum_nonneg (fun j _ => ht i j),(hr i).2⟩
      · norm_num [fixedLo,fixedHi,scaledWitness]
        exact ⟨sum_nonneg (fun j _ => ht j i),(hc i).2⟩
      · norm_num [fixedLo,fixedHi,scaledWitness,(hc i).1]
    · have hh := hf i j
      by_cases h0 : A i j=0 <;> simp [fixedLo,fixedHi,scaledWitness,I,h0] <;> omega
    · have he : (∑ i, ∑ j,F i j)=s*∑ i,dr i := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _ => (hr i).1)
      simp [fixedLo,fixedHi,scaledWitness,he]
      exact mul_nonneg hs.le (sum_nonneg (fun i _ => hdr i))
  obtain ⟨x,hx,hb⟩ := scaled_circulation (MyersonSupportConcreteReserve.src A) (MyersonSupportConcreteReserve.dst A)
      (fixedLo dr dc) (fixedHi A dr dc br bc) (scaledWitness A F) s hs hl hscaled (scaledWitness_balance A F)
  let X (i j : ix n) := x (cell i j)
  have hbit (i j : ix n) : Bit (A i j) (X i j) := by
    have hh := hx (cell i j)
    change 0≤X i j ∧ X i j≤I (A i j≠0) at hh
    by_cases h0 : A i j=0 <;> simp [I,h0] at hh <;> unfold Bit <;> omega
  refine ⟨X,hbit,?_,?_⟩
  · intro i
    have h0 := hb (node 0 i)
    have h1 := hb (node 1 i)
    rw [row0_balance] at h0
    rw [row1_balance] at h1
    have he : (∑ j, (if A i j=2 then 0 else X i j))+(∑ j,two (A i j) (X i j))=∑ j,X i j := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases h : A i j=2 <;> simp [two,h]
    change x (edge 1 i)+(∑ j, if A i j=2 then 0 else X i j)-x (edge 0 i)=0 at h0
    change (∑ j,two (A i j) (X i j))-x (edge 1 i)=0 at h1
    have hb0 := hx (edge 0 i)
    have hb1 := hx (edge 1 i)
    change dr i≤x (edge 0 i) ∧ x (edge 0 i)≤dr i at hb0
    change 0≤x (edge 1 i) ∧ x (edge 1 i)≤br i at hb1
    omega
  · intro j
    have h0 := hb (node 3 j)
    have h1 := hb (node 2 j)
    rw [col3_balance] at h0
    rw [col2_balance] at h1
    have he : (∑ i, (if A i j=2 then 0 else X i j))+(∑ i,two (A i j) (X i j))=∑ i,X i j := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : A i j=2 <;> simp [two,h]
    change x (edge 3 j)-x (edge 2 j)-(∑ i, if A i j=2 then 0 else X i j)=0 at h0
    change x (edge 2 j)-(∑ i,two (A i j) (X i j))=0 at h1
    have hb0 := hx (edge 3 j)
    have hb1 := hx (edge 2 j)
    change dc j≤x (edge 3 j) ∧ x (edge 3 j)≤dc j at hb0
    change 0≤x (edge 2 j) ∧ x (edge 2 j)≤bc j at hb1
    omega

public theorem fixed_profile_scaled_to_signed (A F : ix n → ix n → ℤ) (s : ℤ) (hs : 0<s)
    (P Q : ℕ) (ur uc vr vc : ix n → ℤ)
    (ha : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hR : ∀ i, (∑ j,A i j)%3=((P:ℤ)-(Q:ℤ))%3)
    (hC : ∀ j, (∑ i,A i j)%3=((P:ℤ)-(Q:ℤ))%3)
    (hn : ∀ i, 0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hf : ∀ i j, 0≤F i j ∧ F i j≤s ∧ (A i j=0 → F i j=0))
    (hr : ∀ i, (∑ j,F i j)=s*(target (A i) P Q+vr i-ur i) ∧
      (∑ j,two (A i j) (F i j))≤s*((P:ℤ)-target (A i) P Q-2*ur i-vr i))
    (hc : ∀ j, (∑ i,F i j)=s*(target (fun i => A i j) P Q+vc j-uc j) ∧
      (∑ i,two (A i j) (F i j))≤s*((P:ℤ)-target (fun i => A i j) P Q-2*uc j-vc j)) :
    Signed A P Q := by
  obtain ⟨X,hb,hrow,hcol⟩ := factor_round_scaled A F s hs
    (fun i => target (A i) P Q+vr i-ur i)
    (fun j => target (fun i => A i j) P Q+vc j-uc j)
    (fun i => (P:ℤ)-target (A i) P Q-2*ur i-vr i)
    (fun j => (P:ℤ)-target (fun i => A i j) P Q-2*uc j-vc j) hf hr hc
  exact profile_to_signed A X ur uc vr vc P Q ha
    ⟨hb,hn,hu,hv,fun i => (line_iff_adjusted (A i) (X i) (ur i) (vr i) P Q (ha i) (hR i)).2 (hrow i),
     fun j => (line_iff_adjusted (fun i => A i j) (fun i => X i j) (uc j) (vc j) P Q (fun i => ha i j) (hC j)).2 (hcol j)⟩

end MyersonSupportFixedFactor

namespace MyersonSupportBlockFactor
open Finset BigOperators MyersonSupportLiftBridge MyersonSupportFixedFactor

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
public abbrev BV (I J K : Type*) := Unit ⊕ (I ⊕ (J ⊕ K))
public abbrev BE (I J K : Type*) := I ⊕ ((I × J) ⊕ (J ⊕ K))
@[expose] public def root : BV I J K := .inl ()
@[expose] public def row (i : I) : BV I J K := .inr (.inl i)
@[expose] public def col (j : J) : BV I J K := .inr (.inr (.inl j))
@[expose] public def block (k : K) : BV I J K := .inr (.inr (.inr k))
@[expose] public def bs (g : J → K) : BE I J K → BV I J K
  | .inl _ => root
  | .inr (.inl (i,_)) => row i
  | .inr (.inr (.inl j)) => col j
  | .inr (.inr (.inr k)) => block k
def bd (g : J → K) : BE I J K → BV I J K
  | .inl i => row i
  | .inr (.inl (_,j)) => col j
  | .inr (.inr (.inl j)) => block (g j)
  | .inr (.inr (.inr _)) => root

@[expose] public def arcs {R : Type*} (u : I → R) (x : I → J → R) (v : J → R) (w : K → R) : BE I J K → R
  | .inl i => u i
  | .inr (.inl (i,j)) => x i j
  | .inr (.inr (.inl j)) => v j
  | .inr (.inr (.inr k)) => w k

theorem block_balance (g : J → K) (u : I → ℤ) (x : I → J → ℤ) (v : J → ℤ) (w : K → ℤ) :
    let a := arcs u x v w
    (balance (bs g) (bd g) a root = (∑ i,u i)-(∑ k,w k)) ∧
    (∀ i, balance (bs g) (bd g) a (row i) = (∑ j,x i j)-u i) ∧
    (∀ j, balance (bs g) (bd g) a (col j) = v j-(∑ i,x i j)) ∧
    (∀ k, balance (bs g) (bd g) a (block k) = w k-(∑ j,if g j=k then v j else 0)) := by
  classical
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · simp [balance,bs,bd,root,row,col,block,arcs,Fintype.sum_sum_type,Fintype.sum_prod_type]
  · intro i
    simp [balance,bs,bd,root,row,col,block,arcs,Fintype.sum_sum_type,Fintype.sum_prod_type,
      ← Finset.sum_ite_irrel]
    rw [sum_comm]
    simp
  · intro j
    simp [balance,bs,bd,root,row,col,block,arcs,Fintype.sum_sum_type,Fintype.sum_prod_type,
      ← Finset.sum_ite_irrel]
  · intro k
    simp [balance,bs,bd,root,row,col,block,arcs,Fintype.sum_sum_type,Fintype.sum_prod_type]

@[expose] public def rowLoad (F : I → J → ℤ) (i : I) : ℤ := ∑ j,F i j
@[expose] public def colLoad (F : I → J → ℤ) (j : J) : ℤ := ∑ i,F i j
@[expose] public def blockLoad (g : J → K) (F : I → J → ℤ) (k : K) : ℤ :=
  ∑ j,if g j=k then colLoad F j else 0

theorem scaled_block_balance (g : J → K) (F : I → J → ℤ) (v : BV I J K) :
    balance (bs g) (bd g) (arcs (rowLoad F) F (colLoad F) (blockLoad g F)) v=0 := by
  classical
  have h := block_balance g (rowLoad F) F (colLoad F) (blockLoad g F)
  rcases v with _|i|j|k
  · change balance (bs g) (bd g) (arcs (rowLoad F) F (colLoad F) (blockLoad g F)) root=0
    rw [h.1]
    unfold rowLoad blockLoad colLoad
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j=>F i j)]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun k j=>if g j=k then ∑ i,F i j else 0)]
    simp
  · exact (h.2.1 i).trans (sub_self _)
  · exact (h.2.2.1 j).trans (sub_self _)
  · exact (h.2.2.2 k).trans (sub_self _)

-- A single integral circulation rounds cells, row totals, column totals
-- and totals of an arbitrary partition of the columns. Bounds need not
-- have width one; choose floor/ceil to obtain simultaneous brackets.
public theorem round_blocks (g : J → K) (F : I → J → ℤ) (s : ℤ) (hs : 0<s)
    (C : I → J → ℤ) (lr ur : I → ℤ) (lc uc : J → ℤ) (lb ub : K → ℤ)
    (hn : (∀ i,0≤lr i) ∧ (∀ j,0≤lc j) ∧ (∀ k,0≤lb k))
    (hf : ∀ i j,0≤F i j ∧ F i j≤s*C i j)
    (hr : ∀ i,s*lr i≤rowLoad F i ∧ rowLoad F i≤s*ur i)
    (hc : ∀ j,s*lc j≤colLoad F j ∧ colLoad F j≤s*uc j)
    (hb : ∀ k,s*lb k≤blockLoad g F k ∧ blockLoad g F k≤s*ub k) :
    ∃ X : I → J → ℤ, (∀ i j,0≤X i j ∧ X i j≤C i j) ∧
      (∀ i,lr i≤rowLoad X i ∧ rowLoad X i≤ur i) ∧
      (∀ j,lc j≤colLoad X j ∧ colLoad X j≤uc j) ∧
      (∀ k,lb k≤blockLoad g X k ∧ blockLoad g X k≤ub k) := by
  classical
  let lo := arcs lr (fun _ _=>0) lc lb
  let hi := arcs ur C uc ub
  let f := arcs (rowLoad F) F (colLoad F) (blockLoad g F)
  have hlo (e : BE I J K) : 0≤lo e := by
    rcases e with i|⟨i,j⟩|j|k <;> simp [lo,arcs,hn.1,hn.2.1,hn.2.2]
  have hsc (e : BE I J K) : s*lo e≤f e ∧ f e≤s*hi e := by
    rcases e with i|⟨i,j⟩|j|k
    · exact hr i
    · simpa [lo,hi,f,arcs] using hf i j
    · exact hc j
    · exact hb k
  obtain ⟨z,hz,hbal⟩ := scaled_circulation (bs g) (bd g) lo hi f s hs hlo hsc (scaled_block_balance g F)
  let U (i : I) := z (.inl i)
  let X (i : I) (j : J) := z (.inr (.inl (i,j)))
  let V (j : J) := z (.inr (.inr (.inl j)))
  let W (k : K) := z (.inr (.inr (.inr k)))
  have he : arcs U X V W=z := by
    funext e
    rcases e with i|⟨i,j⟩|j|k <;> rfl
  have h := block_balance g U X V W
  rw [he] at h
  have hR (i : I) : rowLoad X i=U i := by
    have hh := h.2.1 i
    rw [hbal] at hh
    unfold rowLoad
    omega
  have hC (j : J) : colLoad X j=V j := by
    have hh := h.2.2.1 j
    rw [hbal] at hh
    unfold colLoad
    omega
  have hB (k : K) : blockLoad g X k=W k := by
    have hh := h.2.2.2 k
    rw [hbal] at hh
    unfold blockLoad
    simp only [hC]
    omega
  exact ⟨X,fun i j=>hz (.inr (.inl (i,j))),fun i=>by rw [hR]; exact hz (.inl i),
    fun j=>by rw [hC]; exact hz (.inr (.inr (.inl j))),
    fun k=>by rw [hB]; exact hz (.inr (.inr (.inr k)))⟩

-- Direct consumer: each active row has exactly s available positions,
-- and there are at most s active rows. Three integral boosts per active
-- row, at most three per column, with no support outside allowed cells.
theorem three_boost (B : I → J → ℤ) (active : I → Bool) (s : ℤ)
    (hs : 3≤s) (hB : ∀ i j,B i j=0 ∨ B i j=1)
    (hR : ∀ i,rowLoad B i=if active i then s else 0)
    (hA : (∑ i,if active i then (1:ℤ) else 0)≤s)
    (hzero : ∀ i j, active i=false → B i j=0) :
    ∃ X : I → J → ℤ, (∀ i j,0≤X i j ∧ X i j≤B i j) ∧
      (∀ i,rowLoad X i=if active i then 3 else 0) ∧
      (∀ j,colLoad X j≤3) := by
  classical
  let F (i : I) (j : J) := 3*B i j
  let r (i : I) : ℤ := if active i then 3 else 0
  have hf (i : I) (j : J) : 0≤F i j ∧ F i j≤s*B i j := by
    rcases hB i j with h|h <;> simp [F,h] <;> omega
  have hr (i : I) : rowLoad F i=s*r i := by
    unfold rowLoad F
    rw [←mul_sum]
    change 3*rowLoad B i=s*r i
    rw [hR]
    cases he : active i <;> simp [r,he] <;> ring
  have hc (j : J) : 0≤colLoad F j ∧ colLoad F j≤s*3 := by
    constructor
    · exact sum_nonneg (fun i _=>(hf i j).1)
    · have hh : colLoad B j≤∑ i,if active i then (1:ℤ) else 0 := by
        apply sum_le_sum
        intro i _
        have hb := hB i j
        cases h : active i <;> simp [h,hzero i j] <;> omega
      unfold colLoad F
      rw [←mul_sum]
      change 3*colLoad B j≤s*3
      omega
  have htotal : blockLoad (fun _ : J=>()) F ()≤s*(3*(Fintype.card J:ℤ)) := by
    unfold blockLoad
    simp only [if_true]
    calc
      _ ≤ ∑ _j : J,s*3 := sum_le_sum (fun j _=>(hc j).2)
      _ = _ := by simp; ring
  obtain ⟨X,hX,hxR,hxC,hxB⟩ := round_blocks (fun _ : J=>()) F s (by omega)
    B r r (fun _=>0) (fun _=>3) (fun _=>0) (fun _=>3*(Fintype.card J:ℤ))
    ⟨fun i=>by unfold r; split <;> omega,fun _=>le_refl 0,fun _=>le_refl 0⟩ hf
    (fun i=>by rw [hr]; exact ⟨le_refl _,le_refl _⟩)
    (fun j=>by simpa using hc j)
    (fun k=>by cases k; exact ⟨by simp [blockLoad]; exact sum_nonneg (fun j _=>(hc j).1),htotal⟩)
  exact ⟨X,hX,fun i=>by have hh := hxR i; unfold r at hh; omega,fun j=>(hxC j).2⟩

end MyersonSupportBlockFactor

namespace MyersonSupportBAssembly
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve
variable {n : ℕ}

@[expose] public def Tr (A : ix n → ix n → ℤ) : ix n → ix n → ℤ := fun i j => A j i
@[expose] public def Residues (A : ix n → ix n → ℤ) : Prop := ∀ i j, 0≤A i j ∧ A i j≤2
@[expose] public def Margins (A : ix n → ix n → ℤ) (r : ℤ) : Prop :=
  (∀ i, (∑ j,A i j)%3=r) ∧ (∀ j, (∑ i,A i j)%3=r)
def ZeroLine (A : ix n → ix n → ℤ) : Prop :=
  (∃ i, ∀ j, A i j=0) ∨ (∃ j, ∀ i, A i j=0)
@[expose] public def Within (A : ix n → ix n → ℤ) (K : ℕ) : Prop :=
  ∃ P Q : ℕ, P+Q≤K ∧ Signed A P Q

theorem signed_transpose (A : ix n → ix n → ℤ) (P Q : ℕ)
    (hA : Residues A) (h : Signed A P Q) : Signed (Tr A) P Q := by
  have hmod : ∀ i j, A i j%3=A i j := fun i j => by have := hA i j; omega
  have h0 : ∃ L R : List (Equiv.Perm (ix n)), L.length=P ∧ R.length=Q ∧
      ∀ i j, (MyersonSupport.countEntry L i j-MyersonSupport.countEntry R i j)%3=A i j%3 := by
    obtain ⟨L,R,hl,hr,hrep⟩ := h
    exact ⟨L,R,hl,hr,fun i j => (hrep i j).trans (hmod i j).symm⟩
  obtain ⟨X,Y,hX,hY,hXr,hXc,hYr,hYc,hrep⟩ := (MyersonSupport.signed_lift_iff A P Q).1 h0
  have ht := (MyersonSupport.signed_lift_iff (Tr A) P Q).2
    ⟨fun i j => X j i,fun i j => Y j i,fun i j => hX j i,fun i j => hY j i,
     hXc,hXr,hYc,hYr,fun i j => hrep j i⟩
  obtain ⟨L,R,hl,hr,hrep⟩ := ht
  exact ⟨L,R,hl,hr,fun i j => (hrep i j).trans (hmod j i)⟩

public theorem within_transpose (A : ix n → ix n → ℤ) (K : ℕ)
    (hA : Residues A) (h : Within A K) : Within (Tr A) K := by
  obtain ⟨P,Q,hK,hrep⟩ := h
  exact ⟨P,Q,hK,signed_transpose A P Q hA hrep⟩

public theorem within_from_opp (A : ix n → ix n → ℤ) (K : ℕ)
    (hA : Residues A) (h : Within (opp A) K) : Within A K := by
  obtain ⟨P,Q,hK,hrep⟩ := h
  exact ⟨Q,P,by omega,signed_opp_swap A P Q hA hrep⟩

public theorem opp_residues (A : ix n → ix n → ℤ) : Residues (opp A) := by
  intro i j
  unfold opp
  omega

theorem opp_zero_margins (A : ix n → ix n → ℤ) (hA : Residues A)
    (h : Margins A 0) : Margins (opp A) 0 :=
  ⟨fun i => opp_margins (A i) (hA i) (h.1 i),
   fun j => opp_margins (fun i => A i j) (fun i => hA i j) (h.2 j)⟩

theorem double_opposite_trans (A : ix n → ix n → ℤ) (ha : Residues A) :
    Tr (opp (Tr (opp A)))=A := by
  funext i j
  have h := ha i j
  change (-((-A i j)%3))%3=A i j
  omega

-- Canonical orientation J subset C, R disjoint T, with the exact two
-- quantitative budgets used by HIGH and LOW. No extra cut assumed.
@[expose] public def Canonical (A : ix n → ix n → ℤ) : Prop :=
  ∃ r c u v, WeakCert A r c ∧ WeakCert (Tr (opp A)) u v ∧
    (∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2) ∧
    (∀ i, r i≠0 ∧ repeated (A i) c → v i≠2) ∧
    4≤cnt c 2 ∧
    (∑ i, ∑ j, I (c j=2 ∧ A i j=1))≤(n:ℤ)-2*cnt c 2-1 ∧
    hitCount A c v≤repeatCount (Tr (opp A)) u v-3*cnt v 2+1

theorem canonical_of_oriented (A : ix n → ix n → ℤ) (ha : Residues A)
    (r c u v : ix n → ℤ)
    (h1 : WeakCert A r c) (h2 : WeakCert (Tr (opp A)) u v)
    (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2) : Canonical A := by
  classical
  have hsub : repeatCount (Tr (opp A)) u v≤cnt c 2 := by
    unfold repeatCount cnt
    apply sum_le_sum
    intro j _
    by_cases h : u j≠0 ∧ repeated (Tr (opp A) j) v
    · have hh := hJ j h
      simp [I,h,hh]
    · by_cases hh : c j=2 <;> simp [I,h,hh]
  have hs := h2.2.2.2.1
  have hj := h2.2.2.2.2.2.2.1
  have hf := h1.2.2.2.2.1
  have hf4 : 4≤cnt c 2 := by omega
  exact ⟨r,c,u,v,h1,h2,hJ,hR,hf4,primary_C_mass_budget A r c h1,
    secondary_outside_support_budget A r c u v ha h1 h2 hJ hR⟩

theorem nested_to_canonical (A : ix n → ix n → ℤ) (ha : Residues A)
    (h : NestedPair A) : Canonical A ∨ Canonical (Tr (opp A)) := by
  obtain ⟨r,c,u,v,h1,h2,hh⟩ := h
  rcases hh with ⟨hJ,hR⟩|⟨hJ,hR⟩
  · exact Or.inl (canonical_of_oriented A ha r c u v h1 h2 hJ hR)
  · right
    have he := double_opposite_trans A ha
    have h1' : WeakCert (Tr (opp (Tr (opp A)))) r c := by rw [he]; exact h1
    have hJ' : ∀ j, r j≠0 ∧ repeated (Tr (opp (Tr (opp A))) j) c → v j=2 := by rw [he]; exact hR
    exact canonical_of_oriented (Tr (opp A)) (fun i j => opp_residues A j i)
      u v r c h2 h1' hJ' hJ

theorem zero_common_from_two_constructions (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hsize : 8≤(n:ℤ))
    (ha : Residues A) (hm : Margins A 0)
    (hzero : ∀ B : ix n → ix n → ℤ, Residues B → Margins B 0 → ZeroLine B → Within B (4*m+3))
    (hnested : ∀ B : ix n → ix n → ℤ, Residues B → Margins B 0 → Canonical B → Within B (4*m+3)) :
    Within A (4*m+3) := by
  classical
  have liftNested (B : ix n → ix n → ℤ) (hb : Residues B) (hmB : Margins B 0)
      (hp : NestedPair B) : Within B (4*m+3) := by
    rcases nested_to_canonical B hb hp with h|h
    · exact hnested B hb hmB h
    · have hbo := opp_residues B
      have hmo := opp_zero_margins B hb hmB
      have hl := hnested (Tr (opp B)) (fun i j => hbo j i) ⟨hmo.2,hmo.1⟩ h
      have ht := within_transpose (Tr (opp B)) (4*m+3) (fun i j => hbo j i) hl
      exact within_from_opp B (4*m+3) hb ht
  by_cases hz : ZeroLine A
  · exact hzero A ha hm hz
  have hRn : ∀ i, ∃ j,A i j≠0 := by
    intro i
    by_contra h
    push_neg at h
    exact hz (Or.inl ⟨i,h⟩)
  have hCn : ∀ j, ∃ i,A i j≠0 := by
    intro j
    by_contra h
    push_neg at h
    exact hz (Or.inr ⟨j,h⟩)
  rcases signed_or_nested A m hn hsize ha hm.1 hm.2 hRn hCn with h|h|h|h
  · exact ⟨2*m,2*m+3,by omega,h⟩
  · exact ⟨2*m+3,2*m,by omega,h⟩
  · exact liftNested A ha hm h
  · have ht := liftNested (Tr A) (fun i j => ha j i) ⟨hm.2,hm.1⟩ h
    exact within_transpose (Tr A) (4*m+3) (fun i j => ha j i) ht

-- Explicit remaining premises: no hidden solver, no "sorry" standing
-- for the allzero, nested, small-size, or nonzero residue constructions.
theorem classB_from_constructions (m : ℕ) (hm : 2≤m)
    (hsmall : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ, 3*m+2<20 → Residues A →
      (∃ s, Margins A s) → Within A (4*m+3))
    (hnonzero : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ, Residues A → Margins A 1 → Within A (4*m+3))
    (hzero : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ, Residues A → Margins A 0 → ZeroLine A → Within A (4*m+3))
    (hnested : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ, Residues A → Margins A 0 → Canonical A → Within A (4*m+3))
    (A : ix (3*m+2) → ix (3*m+2) → ℤ) (ha : Residues A) (hsm : ∃ s, Margins A s) :
    Within A (4*m+3) := by
  by_cases hsz : 3*m+2<20
  · exact hsmall A hsz ha hsm
  obtain ⟨s,hs⟩ := hsm
  have hs0 := hs.1 (⟨0,by omega⟩ : ix (3*m+2))
  have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hcases with h|h|h
  · rw [h] at hs
    exact zero_common_from_two_constructions A m (by push_cast; ring) (by omega) ha hs hzero hnested
  · rw [h] at hs
    exact hnonzero A ha hs
  · rw [h] at hs
    have neg_margin (v : ix (3*m+2) → ℤ) (hv : ∀ i, 0≤v i ∧ v i≤2)
        (h : (∑ i,v i)%3=2) : (∑ i,(-v i)%3)%3=1 := by
      have he (i : ix (3*m+2)) : v i+(-v i)%3=3*I (v i≠0) := by
        have hi := hv i
        have hh : v i=0 ∨ v i=1 ∨ v i=2 := by omega
        rcases hh with hh|hh|hh <;> norm_num [I,hh]
      have he' : (∑ i,v i)+(∑ i,(-v i)%3)=3*∑ i,I (v i≠0) := by
        rw [←sum_add_distrib,mul_sum]
        exact sum_congr rfl (fun i _ => he i)
      omega
    have hn : Margins (opp A) 1 := ⟨fun i => neg_margin (A i) (ha i) (hs.1 i),
      fun j => neg_margin (fun i => A i j) (fun i => ha i j) (hs.2 j)⟩
    exact within_from_opp A (4*m+3) ha (hnonzero (opp A) (opp_residues A) hn)

end MyersonSupportBAssembly

namespace MyersonSupportCentered
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve MyersonSupportBAssembly
variable {n : ℕ}
@[expose] public def t0 (v : ix n → ℤ) : ℤ := (∑ j,base (v j))/3
def cap0 (m : ℤ) (v : ix n → ℤ) (s : ℤ) : ℤ :=
  I (s=0)*t0 v+I (s=1)*(2*m+1-t0 v)
def graphRowCost0 (m : ℤ) (v : ix n → ℤ) (r r2 : Bool) : ℤ :=
  I (r=false)*t0 v+I (r=true ∧ r2=false)*(2*m+1-t0 v)
def graphColCost0 (m : ℤ) (v : ix n → ℤ) (c c2 : Bool) : ℤ :=
  I (c=true)*t0 v+I (c2=true ∧ c=false)*(2*m+1-t0 v)
def graphCut0 (A : ix n → ix n → ℤ) (m : ℤ)
    (r r2 c c2 : ix n → Bool) : ℤ :=
  (∑ i, graphRowCost0 m (A i) (r i) (r2 i))+
  (∑ j, graphColCost0 m (fun i => A i j) (c j) (c2 j))+
  ∑ i, ∑ j, graphCellCost (A i j) (r i) (r2 i) (c j) (c2 j)

theorem line_budget0 (v : ix n → ℤ) (m : ℤ) (hn : (n:ℤ)=3*m+2)
    (hv : ∀ j,0≤v j ∧ v j≤2) (hs : (∑ j,v j)%3=0) :
    3*t0 v=(∑ j,base (v j)) ∧ 3*(2*m+1-t0 v)=(∑ j,line1 (v j))-1 ∧
    0≤t0 v ∧ 0≤2*m+1-t0 v := by
  have h1 : (∑ j, base (v j))+(∑ j,v j)=3*∑ j,I (v j≠0) := by
    rw [←sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun j _ => (cell_budget _ (hv j)).1)
  have h2 : (∑ j, base (v j))+(∑ j,line1 (v j))=2*(n:ℤ) := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _j : ix n, (2:ℤ) := sum_congr rfl (fun j _ => (cell_budget _ (hv j)).2.1)
      _ = _ := by simp; ring
  have hnn : 0≤∑ j,base (v j) := sum_nonneg (fun j _ => by unfold base; split <;> (try split) <;> omega)
  have hl : 0≤∑ j,line1 (v j) := sum_nonneg (fun j _ => by unfold line1; split <;> (try split) <;> omega)
  unfold t0
  omega

def Good0 (A : ix n → ix n → ℤ) (m : ℕ) : Prop :=
  Residues A ∧ (∀ i,0≤t0 (A i) ∧ 0≤2*(m:ℤ)+1-t0 (A i)) ∧
    (∀ j,0≤t0 (fun i=>A i j) ∧ 0≤2*(m:ℤ)+1-t0 (fun i=>A i j))

theorem good_of_margins0 (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hA : Residues A)
    (hR : ∀ i,(∑ j,A i j)%3=0) (hC : ∀ j,(∑ i,A i j)%3=0) : Good0 A m :=
  ⟨hA,fun i => (line_budget0 (A i) m hn (hA i) (hR i)).2.2,
    fun j => (line_budget0 (fun i=>A i j) m hn (fun i=>hA i j) (hC j)).2.2⟩

def loZ0 (A : ix n → ix n → ℤ) : E n → ℤ
  | .inl (a,i) => if a=0 ∨ a=3 then t0 (rows A a i) else 0
  | .inr _ => 0
@[expose] public def D0 (A : ix n → ix n → ℤ) : ℤ := ∑ i, t0 (A i)
def hiZ0 (A : ix n → ix n → ℤ) (m : ℕ) : E n → ℤ
  | .inl (a,i) => if a=0 ∨ a=3 then t0 (rows A a i)
    else 2*(m:ℤ)+1-t0 (rows A a i)
  | .inr (.inl (i,j)) => I (A i j≠0)
  | .inr (.inr _) => D0 A+D0 (trans A)

theorem caps_valid0 (A : ix n → ix n → ℤ) (m : ℕ) (h : Good0 A m) (e : E n) :
    0≤loZ0 A e ∧ loZ0 A e≤hiZ0 A m e := by
  rcases e with ⟨a,i⟩ | (⟨i,j⟩ | u)
  · have hr := h.2.1 i
    have hc := h.2.2 i
    have ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    rcases ha with h0|h0|h0|h0 <;> subst a <;> norm_num [loZ0,hiZ0,rows] <;> omega
  · simp [loZ0,hiZ0,(ind_bounds (A i j≠0)).1]
  · have h1 : 0≤D0 A := sum_nonneg (fun i _ => (h.2.1 i).1)
    have h2 : 0≤D0 (trans A) := sum_nonneg (fun i _ => (h.2.2 i).1)
    simp [loZ0,hiZ0]; omega

def Net0 (A : ix n → ix n → ℤ) (m : ℕ) (x : E n → ℤ) : Prop :=
  (∀ e, loZ0 A e≤x e ∧ x e≤hiZ0 A m e) ∧
  ∀ v, balance (src A) (dst A) x v=0

theorem network_or_bad_cut0 (A : ix n → ix n → ℤ) (m : ℕ) (h : Good0 A m) :
    (∃ x, Net0 A m x) ∨
    ∃ S : Finset (V n), inCut (src A) (dst A) (hiZ0 A m) S <
       outCut (src A) (dst A) (loZ0 A) S := by
  classical
  let lo (e : E n) := (loZ0 A e).toNat
  let hi (e : E n) := (hiZ0 A m e).toNat
  have hlo (e : E n) : (lo e:ℤ)=loZ0 A e := Int.toNat_of_nonneg (caps_valid0 A m h e).1
  have hhi (e : E n) : (hi e:ℤ)=hiZ0 A m e := Int.toNat_of_nonneg (by have := caps_valid0 A m h e; omega)
  have hle (e : E n) : lo e≤hi e := by have hh := caps_valid0 A m h e; have := hlo e; have := hhi e; omega
  by_cases hh : ∀ S : Finset (V n), outCut (src A) (dst A) (loZ0 A) S ≤ inCut (src A) (dst A) (hiZ0 A m) S
  · left
    have hc (S : Finset (V n)) : -(∑ v∈S, (0:ℤ))+outCut (src A) (dst A) (fun e => (lo e:ℤ)) S ≤
        inCut (src A) (dst A) (fun e => (hi e:ℤ)) S := by simpa only [sum_const_zero,neg_zero,zero_add,hlo,hhi] using hh S
    obtain ⟨x,hx,hb⟩ := bounded_flow_of_cuts (src A) (dst A) lo hi (fun _ => 0) hle (by simp) hc
    exact ⟨x,fun e => by simpa only [hlo,hhi] using hx e,hb⟩
  · right
    push_neg at hh
    exact hh

theorem target_eq_t0 (v : ix n → ℤ) (m : ℕ) (hv : ∀ i, 0≤v i ∧ v i≤2) :
    target v (2*m+1) (2*m+1)=t0 v := by
  have he : (∑ i, mass (v i))=∑ i, base (v i) := by
    apply sum_congr rfl
    intro i _
    have h : v i=0 ∨ v i=1 ∨ v i=2 := by have := hv i; omega
    rcases h with h|h|h <;> norm_num [mass,base,h]
  unfold target t0
  push_cast
  rw [he]
  congr 1
  ring

theorem network_to_signed0 (A : ix n → ix n → ℤ) (m : ℕ)
    (h : Good0 A m) (hR : ∀ i, (∑ j,A i j)%3=0) (hC : ∀ j, (∑ i,A i j)%3=0)
    (x : E n → ℤ) (hx : Net0 A m x) :
    ∃ L R : List (Equiv.Perm (ix n)), L.length=2*m+1 ∧ R.length=2*m+1 ∧
      ∀ i j, (MyersonSupport.countEntry L i j-MyersonSupport.countEntry R i j)%3=A i j := by
  let X (i j : ix n) := x (cell i j)
  have hb (i j : ix n) : Bit (A i j) (X i j) := by
    have hh := hx.1 (cell i j)
    change 0≤X i j ∧ X i j≤I (A i j≠0) at hh
    by_cases h0 : A i j=0 <;> simp [I,h0] at hh <;> unfold Bit <;> omega
  have hrow (i : ix n) : (∑ j, X i j)=x (edge 0 i) ∧
      (∑ j, two (A i j) (X i j))=x (edge 1 i) := by
    have h0 := hx.2 (node 0 i)
    have h1 := hx.2 (node 1 i)
    rw [row0_balance] at h0
    rw [row1_balance] at h1
    have he : (∑ j, (if A i j=2 then 0 else X i j))+(∑ j, two (A i j) (X i j))=∑ j,X i j := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases h : A i j=2 <;> simp [two,h]
    change x (edge 1 i)+(∑ j, if A i j=2 then 0 else X i j)-x (edge 0 i)=0 at h0
    change (∑ j, two (A i j) (X i j))-x (edge 1 i)=0 at h1
    omega
  have hcol (j : ix n) : (∑ i, X i j)=x (edge 3 j) ∧
      (∑ i, two (A i j) (X i j))=x (edge 2 j) := by
    have h0 := hx.2 (node 3 j)
    have h1 := hx.2 (node 2 j)
    rw [col3_balance] at h0
    rw [col2_balance] at h1
    have he : (∑ i, (if A i j=2 then 0 else X i j))+(∑ i, two (A i j) (X i j))=∑ i,X i j := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases h : A i j=2 <;> simp [two,h]
    change x (edge 3 j)-x (edge 2 j)-(∑ i, if A i j=2 then 0 else X i j)=0 at h0
    change x (edge 2 j)-(∑ i, two (A i j) (X i j))=0 at h1
    omega
  apply reserve_to_signed A X (fun _ => 0) (fun _ => 0) (2*m+1) (2*m+1) h.1
  · intro i
    rw [hR i]; push_cast; omega
  · intro j
    rw [hC j]; push_cast; omega
  · exact hb
  · intro i
    unfold ReserveLine
    rw [target_eq_t0 (A i) m (h.1 i),(hrow i).1,(hrow i).2]
    have h0 := hx.1 (edge 0 i)
    have h1 := hx.1 (edge 1 i)
    norm_num [edge,loZ0,hiZ0,rows] at h0 h1
    unfold edge
    push_cast
    omega
  · intro j
    unfold ReserveLine
    rw [target_eq_t0 (fun i => A i j) m (fun i => h.1 i j),(hcol j).1,(hcol j).2]
    have h0 := hx.1 (edge 3 j)
    have h1 := hx.1 (edge 2 j)
    norm_num [edge,loZ0,hiZ0,rows] at h0 h1
    unfold edge
    push_cast
    omega

def delta0 (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n)) (e : E n) : ℤ :=
  (if src A e∉S ∧ dst A e∈S then hiZ0 A m e else 0)-
  (if src A e∈S ∧ dst A e∉S then loZ0 A e else 0)

theorem delta_sum0 (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n)) :
    (∑ e, delta0 A m S e)=inCut (src A) (dst A) (hiZ0 A m) S-outCut (src A) (dst A) (loZ0 A) S := by
  unfold delta0 inCut outCut
  rw [sum_sub_distrib]

theorem cut_both_inside0 (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hs : source∈S) (ht : sink∈S) :
    (∑ e, delta0 A m S e) =
    graphCut0 A (m:ℤ) (outside S 0) (outside S 1) (outside S 3) (outside S 2)-D0 A := by
  classical
  have hr (i : ix n) : delta0 A m S (edge 0 i)+delta0 A m S (edge 1 i)=
      graphRowCost0 (m:ℤ) (A i) (outside S 0 i) (outside S 1 i)-t0 (A i) := by
    by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      norm_num [delta0,src,dst,loZ0,hiZ0,edge,rows,hs,h0,h1,graphRowCost0,outside,I] <;> ring
  have hc (j : ix n) : delta0 A m S (edge 2 j)+delta0 A m S (edge 3 j)=
      graphColCost0 (m:ℤ) (fun i => A i j) (outside S 3 j) (outside S 2 j) := by
    by_cases h0 : node 3 j∈S <;> by_cases h1 : node 2 j∈S <;>
      norm_num [delta0,src,dst,loZ0,hiZ0,edge,rows,ht,h0,h1,graphColCost0,outside,I] <;> ring
  have hx (i j : ix n) : delta0 A m S (cell i j)=graphCellCost (A i j)
       (outside S 0 i) (outside S 1 i) (outside S 3 j) (outside S 2 j) := by
    have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := hA i j; omega
    rcases h with h|h|h <;>
      by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      by_cases h2 : node 3 j∈S <;> by_cases h3 : node 2 j∈S <;>
      norm_num [delta0,src,dst,loZ0,hiZ0,cell,graphCellCost,outside,I,h,h0,h1,h2,h3]
  have hret : delta0 A m S ret=0 := by simp [delta0,src,dst,loZ0,hiZ0,ret,hs,ht]
  rw [sum_edges,hret]
  unfold graphCut0 D0
  have hrr : (∑ i, (delta0 A m S (edge 0 i)+delta0 A m S (edge 1 i))) =
      ∑ i, (graphRowCost0 (m:ℤ) (A i) (outside S 0 i) (outside S 1 i)-t0 (A i)) :=
    sum_congr rfl (fun i _ => hr i)
  have hcc : (∑ j, (delta0 A m S (edge 2 j)+delta0 A m S (edge 3 j))) =
      ∑ j, graphColCost0 (m:ℤ) (fun i => A i j) (outside S 3 j) (outside S 2 j) :=
    sum_congr rfl (fun j _ => hc j)
  simp only [sum_add_distrib,sum_sub_distrib] at hrr hcc
  simp only [hx]
  linarith

theorem cut_both_outside0 (A : ix n → ix n → ℤ) (m : ℕ) (S : Finset (V n))
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hs : source∉S) (ht : sink∉S) :
    (∑ e, delta0 A m S e) =
    graphCut0 (trans A) (m:ℤ) (inside S 3) (inside S 2) (inside S 0) (inside S 1)-D0 (trans A) := by
  classical
  have hr (i : ix n) : delta0 A m S (edge 0 i)+delta0 A m S (edge 1 i)=
      graphColCost0 (m:ℤ) (A i) (inside S 0 i) (inside S 1 i) := by
    by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      norm_num [delta0,src,dst,loZ0,hiZ0,edge,rows,hs,h0,h1,graphColCost0,inside,I] <;> ring
  have hc (j : ix n) : delta0 A m S (edge 2 j)+delta0 A m S (edge 3 j)=
      graphRowCost0 (m:ℤ) (fun i => A i j) (inside S 3 j) (inside S 2 j)-t0 (fun i => A i j) := by
    by_cases h0 : node 3 j∈S <;> by_cases h1 : node 2 j∈S <;>
      norm_num [delta0,src,dst,loZ0,hiZ0,edge,rows,ht,h0,h1,graphRowCost0,inside,I] <;> ring
  have hx (i j : ix n) : delta0 A m S (cell i j)=graphCellCost (A i j)
       (inside S 3 j) (inside S 2 j) (inside S 0 i) (inside S 1 i) := by
    have h : A i j=0 ∨ A i j=1 ∨ A i j=2 := by have := hA i j; omega
    rcases h with h|h|h <;>
      by_cases h0 : node 0 i∈S <;> by_cases h1 : node 1 i∈S <;>
      by_cases h2 : node 3 j∈S <;> by_cases h3 : node 2 j∈S <;>
      norm_num [delta0,src,dst,loZ0,hiZ0,cell,graphCellCost,inside,I,h,h0,h1,h2,h3]
  have hret : delta0 A m S ret=0 := by simp [delta0,src,dst,loZ0,hiZ0,ret,hs,ht]
  have hrr : (∑ i, (delta0 A m S (edge 0 i)+delta0 A m S (edge 1 i))) =
      ∑ i, graphColCost0 (m:ℤ) (A i) (inside S 0 i) (inside S 1 i) :=
    sum_congr rfl (fun i _ => hr i)
  have hcc : (∑ j, (delta0 A m S (edge 2 j)+delta0 A m S (edge 3 j))) =
      ∑ j, (graphRowCost0 (m:ℤ) (fun i => A i j) (inside S 3 j) (inside S 2 j)-t0 (fun i => A i j)) :=
    sum_congr rfl (fun j _ => hc j)
  rw [sum_add_distrib] at hrr
  rw [sum_add_distrib,sum_sub_distrib] at hcc
  rw [sum_edges,hret]
  unfold graphCut0 D0 MyersonSupportReserveCut.trans
  simp only [hx]
  rw [sum_comm (f:=fun i j => graphCellCost (A i j) (inside S 3 j) (inside S 2 j) (inside S 0 i) (inside S 1 i))]
  linarith

theorem mixed_cut_nonneg0 (A : ix n → ix n → ℤ) (m : ℕ) (h : Good0 A m) (S : Finset (V n))
    (hmix : (source∈S ∧ sink∉S) ∨ (source∉S ∧ sink∈S)) :
    outCut (src A) (dst A) (loZ0 A) S ≤ inCut (src A) (dst A) (hiZ0 A m) S := by
  classical
  have hhi (e : E n) : 0≤hiZ0 A m e := by have := caps_valid0 A m h e; omega
  have hlo (e : E n) : 0≤loZ0 A e := (caps_valid0 A m h e).1
  rcases hmix with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · have hbound : outCut (src A) (dst A) (loZ0 A) S ≤ ∑ e, loZ0 A e := by
      unfold outCut
      apply sum_le_sum
      intro e _
      split <;> simp [hlo e]
    have htotal : (∑ e, loZ0 A e)=D0 A+D0 (trans A) := by
      rw [sum_edges]
      simp [loZ0,rows,edge,cell,ret,D0]
      rfl
    have hret : hiZ0 A m ret ≤ inCut (src A) (dst A) (hiZ0 A m) S := by
      unfold inCut
      have hh := single_le_sum (s:=univ) (f:=fun e => if src A e∉S ∧ dst A e∈S then hiZ0 A m e else 0)
        (fun e _ => by split <;> simp [hhi e]) (mem_univ ret)
      simpa [src,dst,ret,hs,ht] using hh
    change D0 A+D0 (trans A) ≤ _ at hret
    omega
  · have hz : outCut (src A) (dst A) (loZ0 A) S=0 := by
      unfold outCut
      rw [sum_edges]
      simp [src,dst,loZ0,edge,cell,ret,hs,ht]
      apply sum_eq_zero
      intro i _
      apply sum_eq_zero
      intro j _
      split <;> split <;> rfl
    rw [hz]
    exact sum_nonneg (fun e _ => by split <;> simp [hhi e])



theorem graph_normalization0 (A : ix n → ix n → ℤ) (m : ℤ)
    (r r2 c c2 : ix n → Bool) :
    (∑ i, cap0 m (A i) (rowStatus (r i) (r2 i)))+
    (∑ j, cap0 m (fun i => A i j) (colStatus (c j) (c2 j)))+
    (∑ i, ∑ j, cross (A i j) (rowStatus (r i) (r2 i)) (colStatus (c j) (c2 j)))≤
      graphCut0 A m r r2 c c2 := by
  have hr : (∑ i, cap0 m (A i) (rowStatus (r i) (r2 i)))=∑ i,graphRowCost0 m (A i) (r i) (r2 i) := by
    apply sum_congr rfl
    intro i _
    cases r i <;> cases r2 i <;> simp [cap0,graphRowCost0,rowStatus,I]
  have hc : (∑ j, cap0 m (fun i=>A i j) (colStatus (c j) (c2 j)))=∑ j,graphColCost0 m (fun i=>A i j) (c j) (c2 j) := by
    apply sum_congr rfl
    intro j _
    cases c j <;> cases c2 j <;> simp [cap0,graphColCost0,colStatus,I]
  have hx := sum_le_sum (s:=univ) (fun i (_ : i∈univ) =>
    sum_le_sum (s:=univ) (fun j (_ : j∈univ) => graph_cell_normalization (A i j) (r i) (r2 i) (c j) (c2 j)))
  unfold graphCut0
  omega

def cellScore (a r c : ℤ) : ℤ := raw a r c+2*I (a=0)*I (r=1)+2*I (a=0)*I (c=1)
def score0 (A : ix n → ix n → ℤ) (r c : ix n → ℤ) : ℤ := ∑ i,∑ j,cellScore (A i j) (r i) (c j)

theorem cap0_identity (v : ix n → ℤ) (m s : ℤ) (hn : (n:ℤ)=3*m+2)
    (hv : ∀ j,0≤v j ∧ v j≤2) (hs : (∑ j,v j)%3=0) :
    3*cap0 m v s=(∑ j,(I (s=0)*base (v j)+I (s=1)*line1 (v j)))-I (s=1) := by
  have h := line_budget0 v m hn hv hs
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  unfold cap0
  calc
    _ = I (s=0)*(3*t0 v)+I (s=1)*(3*(2*m+1-t0 v)) := by ring
    _ = _ := by rw [h.1,h.2.1]; ring

theorem actual_identity0 (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m+2) (hA : Residues A)
    (hr : ∀ i,0≤r i ∧ r i≤2) (hc : ∀ j,0≤c j ∧ c j≤2)
    (hR : ∀ i,(∑ j,A i j)%3=0) (hC : ∀ j,(∑ i,A i j)%3=0) :
    3*((∑ i,cap0 m (A i) (r i))+(∑ j,cap0 m (fun i=>A i j) (c j))+
       (∑ i,∑ j,cross (A i j) (r i) (c j))-D0 A)=score0 A r c-cnt r 1-cnt c 1 := by
  let BR : ℤ := ∑ i,∑ j,(I (r i=0)*base (A i j)+I (r i=1)*line1 (A i j))
  let BC : ℤ := ∑ i,∑ j,(I (c j=0)*base (A i j)+I (c j=1)*line1 (A i j))
  let B0 : ℤ := ∑ i,∑ j,base (A i j)
  let X : ℤ := ∑ i,∑ j,cross (A i j) (r i) (c j)
  have hrr : 3*(∑ i,cap0 m (A i) (r i))=BR-cnt r 1 := by
    unfold BR cnt
    rw [mul_sum,←sum_sub_distrib]
    exact sum_congr rfl (fun i _ => cap0_identity (A i) m (r i) hn (hA i) (hR i))
  have hcc : 3*(∑ j,cap0 m (fun i=>A i j) (c j))=BC-cnt c 1 := by
    unfold BC cnt
    rw [sum_comm (s:=univ),mul_sum,←sum_sub_distrib]
    exact sum_congr rfl (fun j _ => cap0_identity (fun i=>A i j) m (c j) hn (fun i=>hA i j) (hC j))
  have ht : 3*D0 A=B0 := by
    unfold D0 B0
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => (line_budget0 (A i) m hn (hA i) (hR i)).1)
  have hnorm : BR+BC-B0+3*X=score0 A r c := by
    unfold B0 X BR BC score0 cellScore
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,←sum_add_distrib,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simpa only [add_assoc] using cell_normalization (A i j) (r i) (c j) (hA i j) (hr i) (hc j)
  change 3*((∑ i,cap0 m (A i) (r i))+(∑ j,cap0 m (fun i=>A i j) (c j))+X-D0 A)=_
  linarith

theorem cellScore_nn (a r c : ℤ) : 0≤cellScore a r c := by
  have h := raw_nn a r c
  unfold cellScore
  have h0 := (ind_bounds (a=0)).1
  have h1 := (ind_bounds (r=1)).1
  have h2 := (ind_bounds (c=1)).1
  nlinarith [mul_nonneg h0 h1,mul_nonneg h0 h2]

theorem score_rectangle0 (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (hA : Residues A) :
    cnt r 1*cnt c 1≤score0 A r c := by
  have hh (i j : ix n) : I (r i=1)*I (c j=1)≤cellScore (A i j) (r i) (c j) := by
    by_cases hr : r i=1 <;> by_cases hc : c j=1
    · have h := hA i j
      have hv : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
      rcases hv with h|h|h <;> norm_num [cellScore,raw,I,hr,hc,h]
    · simp [I,hc]; exact cellScore_nn _ _ _
    · simp [I,hr]; exact cellScore_nn _ _ _
    · simp [I,hr]; exact cellScore_nn _ _ _
  have hsum := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => sum_le_sum (s:=univ) (fun j (_ : j∈univ) => hh i j))
  simp_rw [←mul_sum] at hsum
  rw [←sum_mul] at hsum
  exact hsum

theorem score_symmetric0 (A : ix n → ix n → ℤ) (r c : ix n → ℤ) :
    score0 (MyersonSupportReserveCut.trans A) c r=score0 A r c := by
  unfold score0
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold cellScore MyersonSupportReserveCut.trans
  rw [raw_sym (A i j) (c j) (r i)]
  ring

def rowScore0 (v : ix n → ℤ) (s : ℤ) (c : ix n → ℤ) : ℤ :=
  (∑ j,raw (v j) s (c j))+2*I (s=1)*zcount v-I (s=1)

theorem score_rows0 (A : ix n → ix n → ℤ) (r c : ix n → ℤ)
    (hc : ∀ j,c j=0 ∨ c j=2) :
    score0 A r c-cnt r 1=∑ i,rowScore0 (A i) (r i) c := by
  unfold score0 cellScore cnt rowScore0
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hz (j : ix n) : I (c j=1)=0 := by rcases hc j with h|h <;> simp [I,h]
  simp only [hz,mul_zero,add_zero,sum_add_distrib,zcount,mul_sum]
  congr 1
  congr 1
  apply sum_congr rfl
  intro j _
  ring

noncomputable local instance (v c : ix n → ℤ) : Decidable (repeated v c) := Classical.propDecidable _

theorem rowScore_lower0 (v c : ix n → ℤ) (s : ℤ)
    (hv : ∀ j,0≤v j ∧ v j≤2) (hc : ∀ j,c j=0 ∨ c j=2) :
    -I (repeated v c)≤rowScore0 v s c := by
  classical
  have hr : 0≤∑ j,raw (v j) s (c j) := sum_nonneg (fun j _ => raw_nn _ _ _)
  have hz : 0≤zcount v := cnt_nn v 0
  by_cases hs : s=1
  · subst s
    by_cases hp : repeated v c
    · simp [rowScore0,I,hp]
      omega
    · have hd := defect_nonneg v c
      have hne : defect v c≠0 := fun h=>hp ((defect_zero_iff v c hv hc).1 h)
      have h0 : defect v c≤(∑ j,raw (v j) 1 (c j))+w (zcount v) := min_le_left _ _
      have hw : w (zcount v)≤2*zcount v := by
        unfold w
        have h := (k_w _ hz).1
        omega
      simp [rowScore0,I,hp]
      omega
  · simp [rowScore0,I,hs]
    split <;> omega

def Majority (A : ix n → ix n → ℤ) : Prop :=
  ∃ c : ix n → ℤ, (∀ j,c j=0 ∨ c j=2) ∧ cnt c 2%3=1 ∧
    3≤repeatCount A (fun _=>1) c ∧ allDense A+3≤2*repeatCount A (fun _=>1) c

theorem majority_of_row_score (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m+2) (ha : Residues A) (hR : ∀ i,(∑ j,A i j)%3=0)
    (hr : ∀ i,0≤r i ∧ r i≤2) (hc : ∀ j,c j=0 ∨ c j=2)
    (hneg : score0 A r c-cnt r 1≤ -3) : Majority A := by
  classical
  let h := repeatCount A (fun _=>1) c
  have hs := score_rows0 A r c hc
  have hb := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => rowScore_lower0 (A i) c (r i) (ha i) hc)
  rw [sum_neg_distrib] at hb
  have hh : (∑ i,I (repeated (A i) c))=h := by unfold h repeatCount; simp
  rw [hh] at hb
  have h3 : 3≤h := by omega
  obtain ⟨i0,hi0,hrep⟩ := repeatCount_pos_witness A (fun _=>1) c (by omega : 0<h)
  have hw : (∑ j,A i0 j)=(n:ℤ)+cnt c 2 := by
    rw [←word_sum c]
    exact sum_congr rfl (fun j _=>hrep j)
  have hf : cnt c 2%3=1 := by have he := hR i0; rw [hw] at he; omega
  have hf0 : 1≤cnt c 2 := by have he := cnt_nn c 2; omega
  have hcnt := cnt_sum c (fun j=>by rcases hc j with h|h <;> omega)
  have hc1 : cnt c 1=0 := by unfold cnt; apply sum_eq_zero; intro j _; rcases hc j with h|h <;> simp [I,h]
  have hf2 : 1≤cnt c 0 := by have he := cnt_nn c 0; omega
  have hhrow (i : ix n) : I (rz A i=0)-2*I (repeated (A i) c)≤rowScore0 (A i) (r i) c := by
    have hbase := rowScore_lower0 (A i) c (r i) (ha i) hc
    by_cases hp : repeated (A i) c
    · by_cases hz : rz A i=0 <;> simp [I,hp,hz] at hbase ⊢ <;> omega
    · by_cases hz : rz A i=0
      · have hd := (row_zero_iff (A i)).1 hz
        have hstat : r i=0 ∨ r i=1 ∨ r i=2 := by have := hr i; omega
        rcases hstat with h0|h1|h2
        · have hmass := row_mass_bound (A i) c (ha i)
          have hzeros : outsideZeros (A i) c=0 := by unfold outsideZeros; simp [I,hd]
          have hraw : (∑ j,raw (A i j) 0 (c j))=outsideMass (A i) c :=
            sum_congr rfl (fun j _=>raw0_small _ _ (ha i j) (hc j))
          simp [I,hp,hz,rowScore0,h0,hraw]
          omega
        · have hmod : (∑ j,A i j)%3=((n:ℤ)+cnt c 2)%3 := by rw [hR i]; omega
          have hdef := dense_defect_ge_two (A i) c (ha i) hc hz hf0 hmod hp
          have hbound : defect (A i) c≤(∑ j,raw (A i j) 1 (c j))+w (zcount (A i)) := min_le_left _ _
          change zcount (A i)=0 at hz
          rw [hz,show w 0=0 by decide] at hbound
          simp [I,hp,hz,rowScore0,h1]
          omega
        · have hraw : cnt c 2≤∑ j,raw (A i j) 2 (c j) :=
            sum_le_sum (fun j _=>dense_raw2 _ _ (ha i j) (hd j) (hc j))
          simp [I,hp,hz,rowScore0,h2]
          omega
      · simp [I,hp,hz] at hbase ⊢
        omega
  have hsum := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => hhrow i)
  rw [sum_sub_distrib,←mul_sum,hh] at hsum
  change allDense A-2*h≤_ at hsum
  exact ⟨c,hc,hf,h3,by omega⟩

theorem majority_of_negative0 (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m+2) (ha : Residues A)
    (hr : ∀ i,0≤r i ∧ r i≤2) (hc : ∀ j,0≤c j ∧ c j≤2)
    (hR : ∀ i,(∑ j,A i j)%3=0) (hC : ∀ j,(∑ i,A i j)%3=0)
    (hneg : score0 A r c-cnt r 1-cnt c 1≤ -3) :
    Majority A ∨ Majority (MyersonSupportReserveCut.trans A) := by
  have hrect := score_rectangle0 A r c ha
  have hb := cnt_nn r 1
  have hq := cnt_nn c 1
  have hcases : cnt r 1=0 ∨ cnt c 1=0 := by
    by_contra! h
    have hm := mul_nonneg (show 0≤cnt r 1-1 by omega) (show 0≤cnt c 1-1 by omega)
    nlinarith
  rcases hcases with h|h
  · right
    have hr' (i : ix n) : r i=0 ∨ r i=2 := by have he := hr i; have hh := cnt_zero r 1 h i; omega
    have he := score_symmetric0 A r c
    exact majority_of_row_score (MyersonSupportReserveCut.trans A) c r m hn (fun i j=>ha j i) hC hc hr' (by omega)
  · left
    have hc' (j : ix n) : c j=0 ∨ c j=2 := by have he := hc j; have hh := cnt_zero c 1 h j; omega
    exact majority_of_row_score A r c m hn ha hR hr hc' (by omega)

theorem majority_of_graph0 (A : ix n → ix n → ℤ) (m : ℕ)
    (r r2 c c2 : ix n → Bool) (hn : (n:ℤ)=3*(m:ℤ)+2)
    (ha : Residues A) (hR : ∀ i,(∑ j,A i j)%3=0) (hC : ∀ j,(∑ i,A i j)%3=0)
    (hneg : graphCut0 A m r r2 c c2<D0 A) :
    Majority A ∨ Majority (MyersonSupportReserveCut.trans A) := by
  have hnorm := graph_normalization0 A m r r2 c c2
  have hident := actual_identity0 A (fun i=>rowStatus (r i) (r2 i)) (fun j=>colStatus (c j) (c2 j)) m hn ha
    (fun i=>rowStatus_range (r i) (r2 i)) (fun j=>colStatus_range (c j) (c2 j)) hR hC
  exact majority_of_negative0 A _ _ m hn ha
    (fun i=>rowStatus_range (r i) (r2 i)) (fun j=>colStatus_range (c j) (c2 j)) hR hC (by omega)

theorem centered_or_majority (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (ha : Residues A)
    (hR : ∀ i,(∑ j,A i j)%3=0) (hC : ∀ j,(∑ i,A i j)%3=0) :
    Signed A (2*m+1) (2*m+1) ∨ Majority A ∨ Majority (MyersonSupportReserveCut.trans A) := by
  classical
  have hg := good_of_margins0 A m hn ha hR hC
  rcases network_or_bad_cut0 A m hg with ⟨x,hx⟩|⟨S,hS⟩
  · exact Or.inl (network_to_signed0 A m hg hR hC x hx)
  · right
    have hd := delta_sum0 A m S
    by_cases hs : source∈S
    · by_cases ht : sink∈S
      · have he := cut_both_inside0 A m S ha hs ht
        exact majority_of_graph0 A m (outside S 0) (outside S 1) (outside S 3) (outside S 2) hn ha hR hC (by omega)
      · have hh := mixed_cut_nonneg0 A m hg S (Or.inl ⟨hs,ht⟩)
        omega
    · by_cases ht : sink∈S
      · have hh := mixed_cut_nonneg0 A m hg S (Or.inr ⟨hs,ht⟩)
        omega
      · have he := cut_both_outside0 A m S ha hs ht
        rcases majority_of_graph0 (MyersonSupportReserveCut.trans A) m (inside S 3) (inside S 2) (inside S 0) (inside S 1) hn (fun i j=>ha j i) hC hR (by omega) with h|h
        · exact Or.inr h
        · exact Or.inl h

theorem zero_row_centered_or_majority (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (ha : Residues A)
    (hR : ∀ i,(∑ j,A i j)%3=0) (hC : ∀ j,(∑ i,A i j)%3=0)
    (i0 : ix n) (hz : ∀ j,A i0 j=0) :
    Signed A (2*m+1) (2*m+1) ∨ Majority A := by
  rcases centered_or_majority A m hn ha hR hC with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    obtain ⟨c,hc,hf,h3,hd⟩ := h
    obtain ⟨j,hj,hrep⟩ := repeatCount_pos_witness (MyersonSupportReserveCut.trans A) (fun _=>1) c (by omega)
    have he := hrep i0
    change A i0 j=word c i0 at he
    rw [hz j] at he
    unfold word at he
    split at he <;> omega

end MyersonSupportCentered

namespace MyersonSupportZeroBoost
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve MyersonSupportFixedFactor MyersonSupportBAssembly MyersonSupportBlockFactor
variable {n : ℕ}

public theorem sum_indicator (S : Finset (ix n)) : (∑ i, I (i∈S))=(S.card:ℤ) := by
  classical
  simp [I,←Finset.sum_filter]

public theorem positive_line (v : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (ha : ∀ j,0≤v j ∧ v j≤2)
    (hm : (∑ j,v j)%3=0) :
    3*target v (2*m+3) (2*m)=(∑ j,base (v j))+3 ∧
    3*((2*m+3:ℕ):ℤ)-3*target v (2*m+3) (2*m)=cnt v 2+2*zcount v+2 := by
  have hmass : (∑ j,mass (v j))=∑ j,base (v j) := by
    apply sum_congr rfl
    intro j _
    have hh := ha j
    have hv : v j=0 ∨ v j=1 ∨ v j=2 := by omega
    rcases hv with h|h|h <;> simp [mass,base,h]
  have ht := target_exact v (2*m+3) (2*m) ha (by rw [hm]; push_cast; omega)
  rw [hmass] at ht
  have h2 : (∑ j,base (v j))+(cnt v 2+2*zcount v)=2*(n:ℤ) := by
    unfold cnt zcount
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    calc
      _ = ∑ _j : ix n,(2:ℤ) := by
        apply sum_congr rfl
        intro j _
        have hh := ha j
        have hv : v j=0 ∨ v j=1 ∨ v j=2 := by omega
        rcases hv with h|h|h <;> simp [base,I,h]
      _ = _ := by simp; ring
  push_cast at *
  omega

def twoload (A B : ix n → ix n → ℤ) (j : ix n) : ℤ := ∑ i,two (A i j) (B i j)

-- Discrete boosts are in units of 1/3. Repeated rows supply the residual
-- column totals uniformly. Only an integer factor is rounded, never U.
theorem complete_boost (A B : ix n → ix n → ℤ) (m : ℕ)
    (R U J : Finset (ix n)) (v : ix n → ℤ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (ha : Residues A) (hm : Margins A 0)
    (hh : 3≤R.card) (hd : Disjoint R U) (hbal : U.card=J.card)
    (hv : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R, A i=v)
    (hzr : ∀ i∈U,2≤zcount (A i))
    (hzc : ∀ j,1≤zcount (fun i=>A i j))
    (hb : ∀ i j,0≤B i j ∧ B i j≤1 ∧ (A i j=0 → B i j=0))
    (hrow : ∀ i,rowLoad B i=3*(1-I (i∈R)-I (i∈U)))
    (hdense : ∀ i, zcount (A i)=0 → (∑ j,two (A i j) (B i j))≤2)
    (hcol : ∀ j,colLoad B j≤(R.card:ℤ) ∧ twoload A B j≤3)
    (hJ : ∀ j∈J, twoload A B j=0 ∧ (2≤zcount (fun i=>A i j) ∨
        (v j=2 ∧ 2≤colLoad B j)))
    (hbias : 3*(∑ j,I (v j=2)*(1-I (j∈J))) - 2*(R.card:ℤ)
        ≤ ∑ j, I (v j=2)*colLoad B j) :
    Within A (4*m+3) := by
  classical
  let h : ℤ := R.card
  let ur (i : ix n) := I (i∈U)
  let uc (j : ix n) := I (j∈J)
  let d (j : ix n) := 3*(1-uc j)-colLoad B j
  let F (i j : ix n) := h*base (A i j)+h*B i j+I (i∈R)*d j
  have hpos : 0<h := by unfold h; omega
  have hh3 : 3≤h := by unfold h; exact_mod_cast hh
  have hU : (∑ i,ur i)=∑ j,uc j := by rw [show (∑ i,ur i)=(U.card:ℤ) from sum_indicator U,show (∑ j,uc j)=(J.card:ℤ) from sum_indicator J,hbal]
  have hBzero (i : ix n) (hi : i∈R ∨ i∈U) (j : ix n) : B i j=0 := by
    have hs := hrow i
    have hnn := (hb i j).1
    have hdu : i∈R → i∉U := fun hr hu => Finset.disjoint_left.mp hd hr hu
    have hdr : i∈U → i∉R := fun hu hr => hdu hr hu
    rcases hi with hr|hu
    · simp [I,hr,hdu hr] at hs
      have he := single_le_sum (s:=univ) (fun k _=>(hb i k).1) (mem_univ j)
      change B i j≤rowLoad B i at he
      omega
    · simp [I,hu,hdr hu] at hs
      have he := single_le_sum (s:=univ) (fun k _=>(hb i k).1) (mem_univ j)
      change B i j≤rowLoad B i at he
      omega
  have hE0 (j : ix n) : 0≤colLoad B j := sum_nonneg (fun i _=>(hb i j).1)
  have hE2 (j : ix n) : twoload A B j≤colLoad B j := by
    unfold twoload colLoad
    apply sum_le_sum
    intro i _
    unfold two
    split <;> simp [(hb i j).1]
  have hDsum : (∑ j,d j)=3*h := by
    have he : (∑ j,colLoad B j)=3*((n:ℤ)-h-U.card) := by
      unfold colLoad
      rw [sum_comm]
      change (∑ i,rowLoad B i)=_
      simp_rw [hrow]
      rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,sum_indicator,sum_indicator]
      simp [h]
    unfold d uc
    rw [sum_sub_distrib,←mul_sum,sum_sub_distrib,sum_indicator,he]
    simp [h,hbal]
    ring
  have hF (i j : ix n) : 0≤F i j ∧ F i j≤3*h ∧ (A i j=0 → F i j=0) := by
    have haij := ha i j
    have hbij := hb i j
    by_cases hi : i∈R
    · have he := congrFun (hrep i hi) j
      have hz := hBzero i (Or.inl hi) j
      have he0 := hE0 j
      have he1 := (hcol j).1
      have hj := ind_bounds (j∈J)
      change _≤h at he1
      rcases hv j with hvj|hvj <;> by_cases hj' : j∈J <;> simp [F,hi,I,he,hvj,hz,base,d,uc,hj'] <;> omega
    · have hres : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
      rcases hres with h0|h1|h2
      · simp [F,I,hi,h0,base,hbij.2.2 h0,hpos.le]
      · simp [F,I,hi,h1,base]
        constructor
        · nlinarith [mul_nonneg hpos.le hbij.1]
        · nlinarith [mul_nonneg hpos.le (show 0≤1-B i j by omega)]
      · simp [F,I,hi,h2,base]
        constructor
        · nlinarith [mul_nonneg hpos.le hbij.1]
        · nlinarith [mul_nonneg hpos.le (show 0≤1-B i j by omega)]
  have hsumR (i : ix n) :
      (∑ j,F i j)=(3*h)*(target (A i) (2*m+3) (2*m)-ur i) := by
    have ht := (positive_line (A i) m hn (ha i) (hm.1 i)).1
    have hB := hrow i
    unfold F
    simp only [sum_add_distrib,←mul_sum,hDsum]
    change h*(∑ j,base (A i j))+h*rowLoad B i+I (i∈R)*(3*h)=_
    rw [hB]
    change h*(∑ j,base (A i j))+h*(3*(1-I (i∈R)-ur i))+I (i∈R)*(3*h)=_
    nlinarith [congrArg (fun a : ℤ=>h*a) ht]
  have hsumC (j : ix n) :
      (∑ i,F i j)=(3*h)*(target (fun i=>A i j) (2*m+3) (2*m)-uc j) := by
    have ht := (positive_line (fun i=>A i j) m hn (fun i=>ha i j) (hm.2 j)).1
    unfold F
    simp only [sum_add_distrib,←mul_sum,←sum_mul,sum_indicator]
    change h*(∑ i,base (A i j))+h*colLoad B j+h*d j=_
    unfold d
    nlinarith [congrArg (fun a : ℤ=>h*a) ht]
  have htwo (a b e : ℤ) (s : ℤ) : two a (s*b+e)=s*two a b+two a e := by
    unfold two
    split <;> ring
  have htb (a : ℤ) : two a (base a)=I (a=2) := by
    by_cases he : a=2 <;> simp [two,base,I,he]
  have hcapR (i : ix n) :
      (∑ j,two (A i j) (F i j))≤(3*h)*(((2*m+3:ℕ):ℤ)-target (A i) (2*m+3) (2*m)-2*ur i) := by
    have ht := (positive_line (A i) m hn (ha i) (hm.1 i)).2
    have hbase : (∑ j,two (A i j) (F i j))=
        h*cnt (A i) 2+h*(∑ j,two (A i j) (B i j))+I (i∈R)*(∑ j,two (A i j) (d j)) := by
      have hcell (j : ix n) : two (A i j) (F i j)=h*I (A i j=2)+h*two (A i j) (B i j)+I (i∈R)*two (A i j) (d j) := by
        by_cases h2 : A i j=2 <;> simp [F,two,base,I,h2]
      simp only [hcell,sum_add_distrib,←mul_sum]
      rfl
    rw [hbase]
    by_cases hi : i∈R
    · have he := hrep i hi
      have hU0 : ur i=0 := by simp [ur,I,Finset.disjoint_left.mp hd hi]
      have hB0 : (∑ j,two (A i j) (B i j))=0 := by simp [hBzero i (Or.inl hi),two]
      have hz : zcount (A i)=0 := (row_zero_iff (A i)).2 (fun j=>by rw [he]; rcases hv j with h|h <;> omega)
      have hD : (∑ j,two (A i j) (d j))≤2*h := by
        rw [he]
        have hsum : (∑ j,two (v j) (d j))=3*(∑ j,I (v j=2)*(1-uc j))-(∑ j,I (v j=2)*colLoad B j) := by
          have hcell (j : ix n) : two (v j) (d j)=3*(I (v j=2)*(1-uc j))-I (v j=2)*colLoad B j := by
            by_cases hj : v j=2 <;> simp [two,I,hj,d] <;> ring
          simp only [hcell,sum_sub_distrib,←mul_sum]
        rw [hsum]
        change 3*(∑ j,I (v j=2)*(1-uc j))-(∑ j,I (v j=2)*colLoad B j)≤2*h
        dsimp [uc,h]
        omega
      rw [hz] at ht
      push_cast at ht ⊢
      simp only [hU0,hB0,I,hi,if_true,mul_zero,zero_mul,add_zero,one_mul,sub_zero]
      nlinarith [congrArg (fun a : ℤ=>h*a) ht,hD]
    · have hU0 := ind_bounds (i∈U)
      have hL : (∑ j,two (A i j) (B i j))≤rowLoad B i := by
        apply sum_le_sum
        intro j _
        unfold two
        split <;> simp [(hb i j).1]
      have hz := cnt_nn (A i) 0
      have hr := hrow i
      change 0≤zcount (A i) at hz
      have he : (∑ j,two (A i j) (B i j))≤2*zcount (A i)+2-6*ur i := by
        by_cases hu : i∈U
        · have hz2 := hzr i hu
          simp [I,hi,hu,ur] at hr ⊢
          omega
        · simp [I,hi,hu,ur] at hr ⊢
          by_cases hz0 : zcount (A i)=0
          · have he := hdense i hz0
            omega
          · omega
      simp [I,hi]
      push_cast at ht ⊢
      nlinarith [congrArg (fun a : ℤ=>h*a) ht,mul_le_mul_of_nonneg_left he hpos.le]
  have hcapC (j : ix n) :
      (∑ i,two (A i j) (F i j))≤(3*h)*(((2*m+3:ℕ):ℤ)-target (fun i=>A i j) (2*m+3) (2*m)-2*uc j) := by
    have ht := (positive_line (fun i=>A i j) m hn (fun i=>ha i j) (hm.2 j)).2
    have hcell (i : ix n) : two (A i j) (F i j)=
        h*I (A i j=2)+h*two (A i j) (B i j)+I (i∈R)*two (v j) (d j) := by
      by_cases hi : i∈R
      · have he := congrFun (hrep i hi) j
        rw [he]
        by_cases h2 : v j=2 <;> simp [F,two,I,hi,he,h2,base]
      · by_cases h2 : A i j=2 <;> simp [F,two,I,hi,h2,base]
    simp only [hcell,sum_add_distrib,←mul_sum,←sum_mul,sum_indicator]
    change h*cnt (fun i=>A i j) 2+h*twoload A B j+h*two (v j) (d j)≤_
    have hz := hzc j
    have htw := (hcol j).2
    have he := hE2 j
    have hlocal : twoload A B j+two (v j) (d j)≤2*zcount (fun i=>A i j)+2-6*uc j := by
      by_cases hj : j∈J
      · obtain ⟨h0,hcase⟩ := hJ j hj
        rcases hcase with h2|⟨hv2,hE⟩
        · rcases hv j with hvj|hvj <;> simp [two,hvj,d,uc,I,hj,h0] <;> omega
        · simp [two,hv2,d,uc,I,hj,h0]
          omega
      · rcases hv j with hvj|hvj <;> simp [two,hvj,d,uc,I,hj] <;> omega
    push_cast at ht ⊢
    nlinarith [congrArg (fun a : ℤ=>h*a) ht,mul_le_mul_of_nonneg_left hlocal hpos.le]
  have hRmod : ∀ i,(∑ j,A i j)%3=(((2*m+3:ℕ):ℤ)-(2*m:ℕ))%3 := by intro i; rw [hm.1 i]; push_cast; omega
  have hCmod : ∀ j,(∑ i,A i j)%3=(((2*m+3:ℕ):ℤ)-(2*m:ℕ))%3 := by intro j; rw [hm.2 j]; push_cast; omega
  have hsigned := fixed_profile_scaled_to_signed A F (3*h) (by omega) (2*m+3) (2*m) ur uc (fun _=>0) (fun _=>0)
      ha hRmod hCmod (fun i=>⟨(ind_bounds _).1,(ind_bounds _).1,le_refl 0,le_refl 0⟩) hU rfl hF
      (fun i=>by simpa only [add_zero,sub_zero] using And.intro (hsumR i) (hcapR i))
      (fun j=>by simpa only [add_zero,sub_zero] using And.intro (hsumC j) (hcapC j))
  exact ⟨2*m+3,2*m,by omega,hsigned⟩

end MyersonSupportZeroBoost

namespace MyersonSupportZeroBoost
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBlockFactor MyersonSupportBAssembly
variable {n : ℕ}

-- Replace one selected two by an unselected one in each bad dense row.
-- The correction costs at most one unit per such row on any column set.
theorem correct_dense_boost (A B : ix n → ix n → ℤ) (R : Finset (ix n))
    (ha : Residues A) (hm : Margins A 0) (hn : (n:ℤ)%3=2)
    (hb : ∀ i j,0≤B i j ∧ B i j≤1 ∧ (A i j=0 → B i j=0))
    (hr : ∀ i,rowLoad B i≤3)
    (hR : ∀ i∈R,rowLoad B i=0 ∧ zcount (A i)=0) :
    ∃ C : ix n → ix n → ℤ,
      (∀ i j,0≤C i j ∧ C i j≤1 ∧ (A i j=0 → C i j=0)) ∧
      (∀ i,rowLoad C i=rowLoad B i) ∧
      (∀ i,zcount (A i)=0 → (∑ j,two (A i j) (C i j))≤2) ∧
      (∀ i j,two (A i j) (C i j)≤two (A i j) (B i j)) ∧
      (∀ i j,A i j=1 → B i j≤C i j) ∧
      (∀ j,colLoad C j≤colLoad B j+allDense A-(R.card:ℤ)) ∧
      (∀ S : Finset (ix n), (∑ j∈S,colLoad B j)-(allDense A-(R.card:ℤ))≤∑ j∈S,colLoad C j) := by
  classical
  let bad (i : ix n) : Prop := zcount (A i)=0 ∧ (∑ j,two (A i j) (B i j))=3
  have htw (i : ix n) : (∑ j,two (A i j) (B i j))≤rowLoad B i := by
    apply sum_le_sum
    intro j _
    unfold two
    split <;> simp [(hb i j).1]
  have hbad (i : ix n) (hi : bad i) :
      ∃ a b : ix n, A i a=2 ∧ B i a=1 ∧ A i b=1 ∧ B i b=0 := by
    have hsum := hi.2
    have ha2 : ∃ a, A i a=2 ∧ B i a=1 := by
      by_contra! hh
      have h0 : (∑ j,two (A i j) (B i j))=0 := by
        apply sum_eq_zero
        intro j _
        have hb0 := hb i j
        by_cases h : A i j=2
        · have hx := hh j h
          simp [two,h]
          omega
        · simp [two,h]
      omega
    obtain ⟨a,haa,hba⟩ := ha2
    have hnz := (row_zero_iff (A i)).1 hi.1
    have h1 : ∃ b,A i b=1 := by
      by_contra! hh
      have h2 (j : ix n) : A i j=2 := by have h := ha i j; have := hnz j; have := hh j; omega
      have hs := hm.1 i
      simp only [h2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
      omega
    obtain ⟨b,hb1⟩ := h1
    have hzero : B i b=0 := by
      have hnonneg (j : ix n) : 0≤B i j-two (A i j) (B i j) := by
        unfold two; split <;> simp [(hb i j).1]
      have he := single_le_sum (s:=univ) (fun j _=>hnonneg j) (mem_univ b)
      rw [sum_sub_distrib] at he
      change B i b-two (A i b) (B i b)≤rowLoad B i-(∑ j,two (A i j) (B i j)) at he
      simp only [two,hb1,show (1:ℤ)≠2 by decide,if_false,sub_zero] at he
      change B i b≤rowLoad B i-(∑ j,two (A i j) (B i j)) at he
      have hbr := hr i
      have hbn := (hb i b).1
      omega
    exact ⟨a,b,haa,hba,hb1,hzero⟩
  let a (i : ix n) : ix n := if h : bad i then Classical.choose (hbad i h) else i
  let b (i : ix n) : ix n := if h : bad i then Classical.choose (Classical.choose_spec (hbad i h)) else i
  have hab (i : ix n) (hi : bad i) : A i (a i)=2 ∧ B i (a i)=1 ∧ A i (b i)=1 ∧ B i (b i)=0 := by
    simpa only [a,b,dif_pos hi] using Classical.choose_spec (Classical.choose_spec (hbad i hi))
  let C (i j : ix n) := B i j+I (bad i ∧ j=b i)-I (bad i ∧ j=a i)
  have hC (i j : ix n) : 0≤C i j ∧ C i j≤1 ∧ (A i j=0 → C i j=0) := by
    have hh := hb i j
    by_cases hi : bad i
    · obtain ⟨ha2,hb2,ha1,hb1⟩ := hab i hi
      have hn : a i≠b i := by intro he; rw [he] at ha2; omega
      by_cases hja : j=a i
      · subst j
        simp [C,I,hi,hn,hb2,ha2]
      · by_cases hjb : j=b i
        · subst j
          simp [C,I,hi,Ne.symm hn,hb1,ha1]
        · simpa [C,I,hi,hja,hjb] using hh
    · simpa [C,I,hi] using hh
  have hsum (i : ix n) : rowLoad C i=rowLoad B i := by
    unfold rowLoad C
    rw [sum_sub_distrib,sum_add_distrib]
    by_cases hi : bad i <;> simp [I,hi]
  have htwo (i j : ix n) : two (A i j) (C i j)≤two (A i j) (B i j) := by
    by_cases hi : bad i
    · obtain ⟨ha2,hb2,ha1,hb1⟩ := hab i hi
      by_cases h2 : A i j=2
      · have hn : j≠b i := by intro he; rw [he] at h2; omega
        simp [C,two,I,hi,h2,hn]
        split <;> omega
      · simp [two,h2]
    · simp [C,I,hi]
  have htwor (i : ix n) : (∑ j,two (A i j) (C i j))≤∑ j,two (A i j) (B i j) := sum_le_sum (fun j _=>htwo i j)
  have hd (i : ix n) (hi : zcount (A i)=0) : (∑ j,two (A i j) (C i j))≤2 := by
    by_cases h : bad i
    · obtain ⟨ha2,hb2,ha1,hb1⟩ := hab i h
      have he (j : ix n) : two (A i j) (C i j)=two (A i j) (B i j)-I (j=a i) := by
        by_cases h2 : A i j=2
        · have hn : j≠b i := by intro hj; rw [hj] at h2; omega
          simp [two,C,I,h,h2,hn]
        · have hn : j≠a i := by intro hj; rw [hj,ha2] at h2; exact h2 rfl
          simp [two,I,h2,hn]
      simp only [he,sum_sub_distrib]
      have ht := h.2
      simp [I]
      omega
    · have h1 := htw i
      have h2 := hr i
      have h3 := htwor i
      change ¬(zcount (A i)=0 ∧ (∑ j,two (A i j) (B i j))=3) at h
      omega
  have hcount : (∑ i,I (bad i))≤allDense A-(R.card:ℤ) := by
    have hloc (i : ix n) : I (bad i)+I (i∈R)≤I (zcount (A i)=0) := by
      by_cases hi : bad i
      · have hn : i∉R := by intro h; have he := (hR i h).1; have hh := htw i; have ht := hi.2; omega
        simp [I,hi,hn,hi.1]
      · by_cases h : i∈R
        · simp [I,hi,h,(hR i h).2]
        · simp [I,hi,h]
          split <;> omega
    have hh := sum_le_sum (s:=univ) (fun i _=>hloc i)
    rw [sum_add_distrib,sum_indicator] at hh
    change _≤allDense A at hh
    omega
  have hcol (j : ix n) : colLoad C j≤colLoad B j+allDense A-(R.card:ℤ) := by
    have hh : colLoad C j≤∑ i,(B i j+I (bad i)) := by
      apply sum_le_sum
      intro i _
      by_cases hi : bad i <;> by_cases hj : j=b i <;> by_cases hk : j=a i <;> simp [C,I,hi,hj,hk] <;> split <;> omega
    rw [sum_add_distrib] at hh
    change colLoad C j≤colLoad B j+_ at hh
    omega
  have hset (S : Finset (ix n)) : (∑ j∈S,colLoad B j)-(allDense A-(R.card:ℤ))≤∑ j∈S,colLoad C j := by
    have he (i : ix n) : (∑ j∈S,B i j)-I (bad i)≤∑ j∈S,C i j := by
      simp only [C,sum_sub_distrib,sum_add_distrib]
      by_cases hi : bad i <;> simp [I,hi] <;> split <;> split <;> omega
    have hh := sum_le_sum (s:=univ) (fun i _=>he i)
    rw [sum_sub_distrib,sum_comm (s:=univ) (t:=S),sum_comm (s:=univ) (t:=S) (f:=C)] at hh
    change (∑ j∈S,colLoad B j)-(∑ i,I (bad i))≤∑ j∈S,colLoad C j at hh
    omega
  have hone (i j : ix n) (hj : A i j=1) : B i j≤C i j := by
    by_cases hi : bad i
    · have ha2 := (hab i hi).1
      have hn : j≠a i := by intro he; rw [he,ha2] at hj; omega
      simp [C,I,hi,hn]
      split <;> omega
    · simp [C,I,hi]
  exact ⟨C,hC,hsum,hd,htwo,hone,hcol,hset⟩

end MyersonSupportZeroBoost

namespace MyersonSupportZeroBoost
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBlockFactor MyersonSupportBAssembly
variable {n : ℕ}

theorem choose_biased (O C : Finset (ix n)) (M : ℕ) (hC : C⊆O) (hM : M≤O.card) :
    ∃ S⊆O, S.card=M ∧ (S∩C).card=min M C.card := by
  classical
  by_cases h : M≤C.card
  · obtain ⟨S,hS,hSc⟩ := exists_subset_card_eq h
    exact ⟨S,hS.trans hC,hSc,by rw [inter_eq_left.mpr hS,hSc,min_eq_left h]⟩
  · have hc := card_sdiff_add_card_eq_card hC
    obtain ⟨S,hS,hSc⟩ := exists_subset_card_eq (s:=O\C) (n:=M-C.card) (by omega)
    have hd : Disjoint C S := by
      rw [disjoint_left]
      intro j hj hs
      exact (mem_sdiff.mp (hS hs)).2 hj
    have hU : C∪S⊆O := union_subset hC (hS.trans sdiff_subset)
    have hcard := card_union_of_disjoint hd
    have hInt : (C∪S)∩C=C := inter_eq_right.mpr subset_union_left
    exact ⟨C∪S,hU,by rw [hcard,hSc]; omega,by rw [hInt,min_eq_right (by omega)]⟩

theorem scalar_bias (h L f M e : ℤ)
    (hh : 3≤h) (hL : 0<L) (hf : 0≤f ∧ 2*f≤h+L)
    (hM : M=max 4 (L+1)) (he : 0≤e ∧ e≤h-3)
    (h0 : 3*f>2*h) : 3*f-2*h≤3*L-3*(M-min M f)-e := by
  by_cases hL3 : 3≤L
  · have hm : M=L+1 := by rw [hM,max_eq_right (by omega)]
    by_cases hfm : f≤M
    · rw [min_eq_right hfm,hm]
      omega
    · rw [min_eq_left (by omega),hm]
      omega
  · have hL2 : L=2 := by omega
    have hh4 : h=4 := by omega
    have hf3 : f=3 := by omega
    rw [hM,hL2,hh4,hf3]
    norm_num
    omega

-- Existence of the boost from concrete reserve sets and an optional
-- preselected one on each of two marked rows. The forced bits only occur
-- on repair columns that are twos in the repeated word.
theorem boost_from_sets (A H : ix n → ix n → ℤ) (m : ℕ)
    (R U J : Finset (ix n)) (v : ix n → ℤ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (ha : Residues A) (hm : Margins A 0)
    (hh : 3≤R.card) (hd : Disjoint R U) (hbal : U.card=J.card)
    (hv : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hzr : ∀ i∈U,2≤zcount (A i))
    (hzc : ∀ j,1≤zcount (fun i=>A i j))
    (hmaj : allDense A+3≤2*(R.card:ℤ))
    (hsmall : 2*((univ.filter fun j : ix n=>v j=2 ∧ j∉J).card)≤n-J.card)
    (hholes : ∀ i, i∉R → i∉U → ∀ j k, j∉J → k∉J → A i j=0 → A i k=0 → j=k)
    (hH : ∀ i j, 0≤H i j ∧ H i j≤1 ∧ (H i j≠0 → i∉R ∧ i∉U ∧ j∈J ∧ v j=2 ∧ A i j=1))
    (hHr : ∀ i,rowLoad H i≤1)
    (hHc : ∀ j,colLoad H j≤3)
    (hJ : ∀ j∈J, 2≤zcount (fun i=>A i j) ∨ (v j=2 ∧ 2≤colLoad H j)) :
    Within A (4*m+3) := by
  classical
  let T : Finset (ix n) := univ\(R∪U)
  let O : Finset (ix n) := univ\J
  let C : Finset (ix n) := O.filter fun j=>v j=2
  let Cfull : Finset (ix n) := univ.filter fun j=>v j=2
  let L : ℕ := T.card
  let h : ℤ := R.card
  let e : ℤ := allDense A-h
  have hT (i : ix n) : i∈T ↔ i∉R ∧ i∉U := by simp [T]
  have hO (j : ix n) : j∈O ↔ j∉J := by simp [O]
  have hC (j : ix n) : j∈C ↔ v j=2 ∧ j∉J := by simp [C,hO,and_comm]
  have hCf (j : ix n) : j∈Cfull ↔ v j=2 := by simp [Cfull]
  have hcsub : C⊆O := filter_subset _ _
  have hcard : T.card+R.card+U.card=n := by
    have he := card_sdiff_add_card_eq_card (subset_univ (R∪U))
    rw [card_union_of_disjoint hd,card_univ,Fintype.card_fin] at he
    unfold T
    omega
  have hOC : O.card=R.card+L := by
    have he := card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ,Fintype.card_fin] at he
    change O.card+J.card=n at he
    unfold L
    omega
  have hf0 : 2*C.card≤R.card+L := by
    have he : C=(univ.filter fun j : ix n=>v j=2 ∧ j∉J) := by ext j; simp [hC]
    rw [he,←hOC]
    have ho : O.card=n-J.card := by unfold O; rw [card_sdiff_of_subset (subset_univ J),card_univ,Fintype.card_fin]
    omega
  have hRz (i : ix n) (hi : i∈R) : zcount (A i)=0 := by
    apply (row_zero_iff (A i)).2
    intro j
    rw [hrep i hi]
    rcases hv j with h1|h2 <;> omega
  have he0 : 0≤e := by
    have he : (∑ i,I (i∈R))≤allDense A := by
      unfold allDense
      apply sum_le_sum
      intro i _
      by_cases hi : i∈R
      · simp [I,hi,show rz A i=0 from hRz i hi]
      · simp [I,hi]; split <;> omega
    rw [sum_indicator] at he
    unfold e h
    omega
  have he1 : e≤h-3 := by unfold e h; omega
  have hH0 (i : ix n) (hi : i∉T) (j : ix n) : H i j=0 := by
    by_contra hne
    have hh := (hH i j).2.2 hne
    exact hi ((hT i).2 ⟨hh.1,hh.2.1⟩)
  have hHj (i j : ix n) (hj : j∉J) : H i j=0 := by
    by_contra hne
    exact hj ((hH i j).2.2 hne).2.2.1
  have hCsum : (∑ j,I (v j=2)*(1-I (j∈J)))=(C.card:ℤ) := by
    have he (j : ix n) : I (v j=2)*(1-I (j∈J))=I (j∈C) := by
      by_cases h1 : v j=2 <;> by_cases h2 : j∈J <;> simp [I,hC,h1,h2]
    simp only [he,sum_indicator]
  have hCfullsum (B : ix n → ix n → ℤ) : (∑ j,I (v j=2)*colLoad B j)=∑ j∈Cfull,colLoad B j := by
    unfold Cfull
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : v j=2 <;> simp [I,hj]
  by_cases hL0 : L=0
  · have hTe : T=∅ := card_eq_zero.mp hL0
    have hh0 (i : ix n) : i∈R ∨ i∈U := by
      by_contra! h
      have he := (hT i).2 h
      simp [hTe] at he
    have hHZ (i j : ix n) : H i j=0 := hH0 i (by simp [hTe]) j
    apply complete_boost A (fun _ _=>0) m R U J v hn ha hm hh hd hbal hv hrep hzr hzc
    · simp
    · intro i
      rcases hh0 i with hR|hU
      · have hu : i∉U := fun hu=>disjoint_left.mp hd hR hu
        simp [rowLoad,I,hR,hu]
      · have hr : i∉R := fun hr=>disjoint_left.mp hd hr hU
        simp [rowLoad,I,hr,hU]
    · simp [two]
    · intro j
      simp [twoload,colLoad,two]
    · intro j hj
      have hj' := hJ j hj
      have he : colLoad H j=0 := by simp [colLoad,hHZ]
      simp [he] at hj'
      simp [twoload,colLoad,two,hj']
    · rw [hCsum]
      simp [colLoad]
      omega
  have hL : 0<L := by omega
  let M : ℕ := max 4 (L+1)
  have hM : M≤O.card := by rw [hOC]; unfold M; omega
  obtain ⟨S,hS,hSc,hSbias⟩ := choose_biased O C M hcsub hM
  let s : ℤ := (M:ℤ)-1
  have hs : 3≤s := by unfold s M; omega
  have hsL : (L:ℤ)≤s := by unfold s M; omega
  have hAllowed (i : ix n) (hi : i∈T) : M-1≤(S.filter fun j=>A i j≠0).card := by
    have hh0 : (S.filter fun j=>A i j=0).card≤1 := by
      apply card_le_one.mpr
      intro j hj k hk
      have hj' := mem_filter.mp hj
      have hk' := mem_filter.mp hk
      exact hholes i ((hT i).1 hi).1 ((hT i).1 hi).2 j k
        ((hO j).1 (hS hj'.1)) ((hO k).1 (hS hk'.1)) hj'.2 hk'.2
    have he := card_filter_add_card_filter_not (s:=S) (p:=fun j=>A i j=0)
    have he' : (S.filter fun j=>A i j=0).card+(S.filter fun j=>A i j≠0).card=S.card := by simpa only [ne_eq] using he
    omega
  have hchoose (i : ix n) : ∃ W : Finset (ix n),
      W⊆S ∧ (∀ j∈W,A i j≠0) ∧ W.card=(if i∈T then M-1 else 0) := by
    by_cases hi : i∈T
    · obtain ⟨W,hW,hWc⟩ := exists_subset_card_eq (hAllowed i hi)
      exact ⟨W,hW.trans (filter_subset _ _),fun j hj=>(mem_filter.mp (hW hj)).2,by simp [hi,hWc]⟩
    · exact ⟨∅,by simp,by simp,by simp [hi]⟩
  let W (i : ix n) := Classical.choose (hchoose i)
  have hW (i : ix n) := Classical.choose_spec (hchoose i)
  let d (i : ix n) : ℤ := 3*I (i∈T)-rowLoad H i
  have hHr0 (i : ix n) : 0≤rowLoad H i := sum_nonneg (fun j _=>(hH i j).1)
  have hd0 (i : ix n) : 0≤d i ∧ d i≤3 := by
    by_cases hi : i∈T
    · have ht := hHr i
      have ht0 := hHr0 i
      simp [d,I,hi]
      omega
    · have he : rowLoad H i=0 := by simp [rowLoad,hH0 i hi]
      simp [d,I,hi,he]
  let D (i j : ix n) : ℤ := I (j∈W i)
  let F (i j : ix n) : ℤ := d i*D i j
  have hf (i j : ix n) : 0≤F i j ∧ F i j≤s*D i j := by
    have hh := hd0 i
    by_cases hj : j∈W i <;> simp [F,D,I,hj] <;> omega
  have hr (i : ix n) : rowLoad F i=s*d i := by
    unfold rowLoad F D
    rw [←mul_sum,sum_indicator,(hW i).2.2]
    by_cases hi : i∈T
    · simp [hi,s]
      have hm4 : 1≤M := by unfold M; omega
      rw [Nat.cast_sub hm4]
      ring
    · have hz : rowLoad H i=0 := by simp [rowLoad,hH0 i hi]
      simp [d,I,hi,hz]
  have hc (j : ix n) : 0≤colLoad F j ∧ colLoad F j≤s*3 := by
    constructor
    · exact sum_nonneg (fun i _=>(hf i j).1)
    · have hsum : colLoad F j≤∑ i,3*I (i∈T) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i∈T
        · have hh := hd0 i
          by_cases hj : j∈W i <;> simp [F,D,I,hi,hj] <;> omega
        · have hz : rowLoad H i=0 := by simp [rowLoad,hH0 i hi]
          simp [F,d,I,hi,hz]
      rw [←mul_sum,sum_indicator] at hsum
      change colLoad F j≤3*(L:ℤ) at hsum
      omega
  have htotal : blockLoad (fun _ : ix n=>()) F ()≤s*(3*(n:ℤ)) := by
    unfold blockLoad
    simp only [if_true]
    calc
      _ ≤ ∑ _j : ix n,s*3 := sum_le_sum (fun j _=>(hc j).2)
      _ = _ := by simp; ring
  obtain ⟨X,hX,hxR,hxC,hxB⟩ := round_blocks (fun _ : ix n=>()) F s (by omega)
    D d d (fun _=>0) (fun _=>3) (fun _=>0) (fun _=>3*(n:ℤ))
    ⟨fun i=>(hd0 i).1,fun _=>le_refl 0,fun _=>le_refl 0⟩ hf
    (fun i=>by rw [hr]; exact ⟨le_refl _,le_refl _⟩)
    (fun j=>by simpa using hc j)
    (fun k=>by cases k; exact ⟨by simp [blockLoad]; exact sum_nonneg (fun j _=>(hc j).1),htotal⟩)
  let B (i j : ix n) := X i j+H i j
  have hX0 (i j : ix n) (hj : j∉W i) : X i j=0 := by
    have he := hX i j
    simp [D,I,hj] at he
    omega
  have hXJ (i j : ix n) (hj : j∈J) : X i j=0 := by
    apply hX0
    intro he
    exact ((hO j).1 (hS ((hW i).1 he))) hj
  have hXoutside (i j : ix n) (hj : j∉S) : X i j=0 := hX0 i j (fun he=>hj ((hW i).1 he))
  have hB (i j : ix n) : 0≤B i j ∧ B i j≤1 ∧ (A i j=0 → B i j=0) := by
    have hx := hX i j
    have hh := hH i j
    have hx0 : A i j=0 → X i j=0 := fun ha0=>hX0 i j (fun hj=>((hW i).2.1 j hj) ha0)
    have hh0 : A i j=0 → H i j=0 := by
      intro h0
      by_contra hne
      have he := (hH i j).2.2 hne
      omega
    refine ⟨by unfold B; omega,?_,fun hz=>by simp [B,hx0 hz,hh0 hz]⟩
    by_cases hj : j∈J
    · simp [B,hXJ i j hj]
      omega
    · have hD : D i j≤1 := (ind_bounds _).2
      simp [B,hHj i j hj]
      omega
  have hBr (i : ix n) : rowLoad B i=3*I (i∈T) := by
    unfold rowLoad B
    rw [sum_add_distrib]
    change rowLoad X i+rowLoad H i=_
    have hx := hxR i
    unfold d at hx
    omega
  have hBc (j : ix n) : colLoad B j≤3 := by
    unfold colLoad B
    rw [sum_add_distrib]
    by_cases hj : j∈J
    · simp [hXJ _ _ hj]
      exact hHc j
    · simp [hHj _ _ hj]
      exact (hxC j).2
  have hBr' (i : ix n) : rowLoad B i≤3 := by rw [hBr]; have he := ind_bounds (i∈T); omega
  have hR0 (i : ix n) (hi : i∈R) : rowLoad B i=0 ∧ zcount (A i)=0 := by
    refine ⟨?_,hRz i hi⟩
    rw [hBr]
    simp [I,hT,hi]
  obtain ⟨B',hB',hr',hd',htwo',hone',hc',hset'⟩ := correct_dense_boost A B R ha hm (by omega) hB hBr' hR0
  have hBrow (i : ix n) : rowLoad B' i=3*(1-I (i∈R)-I (i∈U)) := by
    rw [hr',hBr]
    by_cases hR : i∈R <;> by_cases hU : i∈U
    · exact False.elim (disjoint_left.mp hd hR hU)
    · simp [I,hT,hR,hU]
    · simp [I,hT,hR,hU]
    · simp [I,hT,hR,hU]
  have hBt (j : ix n) : twoload A B' j≤twoload A B j := sum_le_sum (fun i _=>htwo' i j)
  have hBt0 (j : ix n) : twoload A B j≤colLoad B j := by
    apply sum_le_sum
    intro i _
    unfold two
    split <;> simp [(hB i j).1]
  have hBcol (j : ix n) : colLoad B' j≤(R.card:ℤ) ∧ twoload A B' j≤3 := by
    have hb := hBc j
    have hc := hc' j
    have h2 := hBt j
    have h3 := hBt0 j
    unfold e h at he1
    exact ⟨by omega,by omega⟩
  have hBJ (j : ix n) (hj : j∈J) : twoload A B' j=0 ∧ (2≤zcount (fun i=>A i j) ∨ (v j=2 ∧ 2≤colLoad B' j)) := by
    have htb : twoload A B j=0 := by
      unfold twoload
      apply sum_eq_zero
      intro i _
      have he : B i j=H i j := by simp [B,hXJ i j hj]
      rw [he]
      by_cases hh : H i j=0
      · simp [two,hh]
      · have ht := (hH i j).2.2 hh
        simp [two,ht.2.2.2.2]
    have htn : 0≤twoload A B' j := sum_nonneg (fun i _=>by unfold two; split <;> simp [(hB' i j).1])
    have ht := hBt j
    refine ⟨by omega,?_⟩
    rcases hJ j hj with hh|⟨hv2,hh⟩
    · exact Or.inl hh
    · right
      refine ⟨hv2,hh.trans ?_⟩
      apply sum_le_sum
      intro i _
      by_cases hz : H i j=0
      · rw [hz]; exact (hB' i j).1
      · have he := (hH i j).2.2 hz
        have hHbij : H i j=B i j := by simp [B,hXJ i j hj]
        rw [hHbij]
        exact hone' i j he.2.2.2.2
  have hBtotal : (∑ j,colLoad B j)=3*(L:ℤ) := by
    unfold colLoad
    rw [sum_comm]
    change (∑ i,rowLoad B i)=_
    simp only [hBr,←mul_sum,sum_indicator,L]
  have hSoutside : ∑ j∈(univ\Cfull),colLoad B j≤3*((S\C).card:ℤ) := by
    have hzero (j : ix n) (hj : j∉Cfull) (hs : j∉S\C) : colLoad B j=0 := by
      have hv0 : v j≠2 := fun h=>(hj ((hCf j).2 h))
      have hSn : j∉S := by
        intro ht
        exact hs (mem_sdiff.mpr ⟨ht,fun h=>hv0 ((hC j).1 h).1⟩)
      unfold colLoad
      apply sum_eq_zero
      intro i _
      have hH0 : H i j=0 := by by_contra hne; exact hv0 ((hH i j).2.2 hne).2.2.2.1
      simp [B,hXoutside i j hSn,hH0]
    have hsub : S\C⊆univ\Cfull := by
      intro j hj
      obtain ⟨hs,hc⟩ := mem_sdiff.mp hj
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro hcf
      exact hc ((hC j).2 ⟨(hCf j).1 hcf,(hO j).1 (hS hs)⟩)
    rw [←sum_subset hsub (fun j hj hn=>hzero j (mem_sdiff.mp hj).2 hn)]
    calc
      _ ≤ ∑ j∈S\C,(3:ℤ) := sum_le_sum (fun j _=>hBc j)
      _ = _ := by simp; ring
  have hSsize : (S\C).card=M-min M C.card := by rw [card_sdiff,inter_comm,hSbias,hSc]
  have hbias : 3*(C.card:ℤ)-2*h≤∑ j∈Cfull,colLoad B' j := by
    by_cases he : 3*(C.card:ℤ)≤2*h
    · have hh0 : 0≤∑ j∈Cfull,colLoad B' j := sum_nonneg (fun j _=>sum_nonneg (fun i _=>(hB' i j).1))
      omega
    · have hsum := sum_sdiff (s₁:=Cfull) (s₂:=univ) (f:=fun j=>colLoad B j) (subset_univ Cfull)
      have hl := hset' Cfull
      have hscal := scalar_bias h (L:ℤ) (C.card:ℤ) (M:ℤ) e (by unfold h; omega) (by omega)
        (by constructor
            · omega
            · have hc : ((2*C.card:ℕ):ℤ)≤((R.card+L:ℕ):ℤ) := by exact_mod_cast hf0
              push_cast at hc
              exact hc)
        (by unfold M; push_cast; rfl) ⟨he0,he1⟩ (by omega)
      rw [hSsize] at hSoutside
      have hcast : ((M-min M C.card:ℕ):ℤ)=(M:ℤ)-min (M:ℤ) (C.card:ℤ) := by
        rw [Nat.cast_sub (min_le_left _ _)]
        push_cast
        rfl
      rw [hcast] at hSoutside
      unfold e h at hscal
      omega
  apply complete_boost A B' m R U J v hn ha hm hh hd hbal hv hrep hzr hzc hB' hBrow hd' hBcol hBJ
  rw [hCsum,hCfullsum]
  exact hbias

end MyersonSupportZeroBoost

namespace MyersonSupportZeroBoost
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBlockFactor MyersonSupportBAssembly MyersonSupportCentered
variable {n : ℕ}

theorem zero_count_card (v : ix n → ℤ) : zcount v=((univ.filter fun i=>v i=0).card:ℤ) := by
  rw [←sum_indicator]
  unfold zcount
  apply sum_congr rfl
  intro i _
  simp

theorem zero_count_one (v : ix n → ℤ) (i : ix n) (hi : v i=0) : 1≤zcount v := by
  rw [zero_count_card]
  have hm : i∈univ.filter (fun j=>v j=0) := by simp [hi]
  exact_mod_cast card_pos.mpr ⟨i,hm⟩

theorem zero_count_two (v : ix n → ℤ) (i j : ix n) (hi : v i=0) (hj : v j=0) (hne : i≠j) : 2≤zcount v := by
  rw [zero_count_card]
  have hsub : ({i,j}:Finset (ix n))⊆univ.filter (fun j=>v j=0) := by
    intro k hk
    simp at hk
    rcases hk with h|h <;> subst k <;> simp [hi,hj]
  have hc := card_le_card hsub
  have he : ({i,j}:Finset (ix n)).card=2 := by simp [hne]
  rw [he] at hc
  exact_mod_cast hc

theorem opp_count_zero (v : ix n → ℤ) (ha : ∀ i,0≤v i ∧ v i≤2) :
    zcount (fun i=>(-v i)%3)=zcount v := by
  unfold zcount
  apply sum_congr rfl
  intro i _
  have h := ha i
  have hv : (-v i)%3=0 ↔ v i=0 := by omega
  simp [hv]

theorem opp_dense (A : ix n → ix n → ℤ) (ha : Residues A) :
    allDense (opp A)=allDense A := by
  unfold allDense
  apply sum_congr rfl
  intro i _
  have h : rz (opp A) i=rz A i := opp_count_zero (A i) (ha i)
  rw [h]

theorem repair_sets (A : ix n → ix n → ℤ) (R : Finset (ix n)) (v : ix n → ℤ) (i0 : ix n)
    (hsize : 8≤n) (hv : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hzero : ∀ j,A i0 j=0) (hmulti : ∃ j,2≤zcount (fun i=>A i j)) :
    ∃ U J : Finset (ix n), Disjoint R U ∧ U.card=J.card ∧
      (∀ i∈U,2≤zcount (A i)) ∧ (∀ j∈J,2≤zcount (fun i=>A i j)) ∧
      (∀ i, i∉R → i∉U → ∀ j k, j∉J → k∉J → A i j=0 → A i k=0 → j=k) := by
  classical
  let U2 : Finset (ix n) := univ.filter fun i=>2≤zcount (A i)
  let J2 : Finset (ix n) := univ.filter fun j=>2≤zcount (fun i=>A i j)
  let Z : Finset (ix n) := univ.filter fun i=>∀ j,A i j=0
  let q := min U2.card J2.card
  have hZ (i : ix n) : i∈Z ↔ ∀ j,A i j=0 := by simp [Z]
  have hU2 (i : ix n) : i∈U2 ↔ 2≤zcount (A i) := by simp [U2]
  have hJ2 (j : ix n) : j∈J2 ↔ 2≤zcount (fun i=>A i j) := by simp [J2]
  have hZsub : Z⊆U2 := by
    intro i hi
    apply (hU2 i).2
    have he := (hZ i).1 hi
    unfold zcount
    simp [he,I]
    omega
  have hZpos : 0<Z.card := card_pos.mpr ⟨i0,(hZ i0).2 hzero⟩
  have hUpos : 0<U2.card := by have he := card_le_card hZsub; omega
  have hJpos : 0<J2.card := by obtain ⟨j,hj⟩ := hmulti; exact card_pos.mpr ⟨j,(hJ2 j).2 hj⟩
  have hZq : Z.card≤q := by
    apply le_min (card_le_card hZsub)
    by_cases hz : Z.card≤1
    · omega
    · have hall : J2=univ := by
        apply eq_of_subset_of_card_le (subset_univ _)
        have htwo : ∃ i∈Z,∃ j∈Z,i≠j := by
          by_contra! h
          have hle : Z.card≤1 := card_le_one.mpr (fun i hi j hj=>h i hi j hj)
          omega
        obtain ⟨a,haZ,b,hbZ,hab⟩ := htwo
        have hu : (univ : Finset (ix n))⊆J2 := by
          intro j _
          exact (hJ2 j).2 (zero_count_two (fun i=>A i j) a b ((hZ a).1 haZ j) ((hZ b).1 hbZ j) hab)
        exact card_le_card hu
      rw [hall]
      exact card_le_card (subset_univ Z)
  have hQ : q≤U2.card := min_le_left _ _
  have hQ' : q≤J2.card := min_le_right _ _
  have hsdf := card_sdiff_add_card_eq_card hZsub
  obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq (s:=U2\Z) (n:=q-Z.card) (by omega)
  let U := Z∪T
  have hTU : T⊆U2 := hT.trans sdiff_subset
  have hUsub : U⊆U2 := union_subset hZsub hTU
  have hdis : Disjoint Z T := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp (hT hj)).2 hi
  have hUc : U.card=q := by unfold U; rw [card_union_of_disjoint hdis,hTc]; omega
  obtain ⟨J,hJ,hJc⟩ := exists_subset_card_eq hQ'
  have hbal : U.card=J.card := hUc.trans hJc.symm
  have hd : Disjoint R U := by
    rw [disjoint_left]
    intro i hi hu
    have hz : zcount (A i)=0 := (row_zero_iff (A i)).2 (fun j=>by rw [hrep i hi]; rcases hv j with h|h <;> omega)
    have hnz := (hU2 i).1 (hUsub hu)
    omega
  have hholes (i : ix n) (hi : i∉R) (hu : i∉U) (j k : ix n)
      (hj : j∉J) (hk : k∉J) (ha0 : A i j=0) (ha1 : A i k=0) : j=k := by
    by_cases hq : U2.card≤J2.card
    · have he : U=U2 := eq_of_subset_of_card_le hUsub (by rw [hUc,show q=U2.card from min_eq_left hq])
      have hz : zcount (A i)<2 := by by_contra! hh; apply hu; rw [he]; exact (hU2 i).2 hh
      by_contra hne
      have he := zero_count_two (A i) j k ha0 ha1 hne
      omega
    · have he : J=J2 := eq_of_subset_of_card_le hJ (by rw [hJc,show q=J2.card from min_eq_right (by omega)])
      have hi0 : i≠i0 := by intro h; subst i; exact hu (mem_union_left _ ((hZ i0).2 hzero))
      have hz := zero_count_two (fun i=>A i j) i i0 ha0 (hzero j) hi0
      apply False.elim
      apply hj
      rw [he]
      exact (hJ2 j).2 hz
  exact ⟨U,J,hd,hbal,fun i hi=>(hU2 i).1 (hUsub hi),fun j hj=>(hJ2 j).1 (hJ hj),hholes⟩

end MyersonSupportZeroBoost

namespace MyersonSupportZeroBoost
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBlockFactor MyersonSupportBAssembly MyersonSupportCentered
variable {n : ℕ}

theorem count_one_two (v : ix n → ℤ) (ha : ∀ i,0≤v i ∧ v i≤2) :
    (∑ i,v i)=cnt v 1+2*cnt v 2 := by
  unfold cnt
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hi := ha i
  have he : v i=0 ∨ v i=1 ∨ v i=2 := by omega
  rcases he with h|h|h <;> norm_num [I,h]

theorem count_card (v : ix n → ℤ) (k : ℤ) : cnt v k=((univ.filter fun i=>v i=k).card:ℤ) := by
  rw [←sum_indicator]
  unfold cnt
  apply sum_congr rfl
  intro i _
  simp

theorem complement_support (v : ix n → ℤ) (J : Finset (ix n)) (hv : ∀ j,v j=1 ∨ v j=2) :
    (univ.filter fun j : ix n=>v j=2 ∧ j∉J).card+
    (univ.filter fun j : ix n=>(-v j)%3=2 ∧ j∉J).card=n-J.card := by
  classical
  let O := (univ : Finset (ix n))\J
  have h1 : (univ.filter fun j : ix n=>v j=2 ∧ j∉J)=O.filter (fun j=>v j=2) := by ext j; simp [O,and_comm]
  have h2 : (univ.filter fun j : ix n=>(-v j)%3=2 ∧ j∉J)=O.filter (fun j=>¬v j=2) := by
    ext j
    have hh : (-v j)%3=2 ↔ ¬v j=2 := by rcases hv j with h|h <;> omega
    simp [O,hh,and_comm]
  rw [h1,h2,card_filter_add_card_filter_not]
  unfold O
  rw [card_sdiff_of_subset (subset_univ J),card_univ,Fintype.card_fin]

theorem boost_both_signs (A : ix n → ix n → ℤ) (m : ℕ)
    (R U J : Finset (ix n)) (v : ix n → ℤ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (ha : Residues A) (hm : Margins A 0)
    (hh : 3≤R.card) (hd : Disjoint R U) (hbal : U.card=J.card)
    (hv : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hzr : ∀ i∈U,2≤zcount (A i))
    (hzc : ∀ j,1≤zcount (fun i=>A i j))
    (hmaj : allDense A+3≤2*(R.card:ℤ))
    (hholes : ∀ i, i∉R → i∉U → ∀ j k, j∉J → k∉J → A i j=0 → A i k=0 → j=k)
    (hjz : ∀ j∈J,2≤zcount (fun i=>A i j)) : Within A (4*m+3) := by
  classical
  by_cases hsmall : 2*((univ.filter fun j : ix n=>v j=2 ∧ j∉J).card)≤n-J.card
  · exact boost_from_sets A (fun _ _=>0) m R U J v hn ha hm hh hd hbal hv hrep hzr hzc hmaj hsmall hholes
      (by simp) (by simp [rowLoad]) (by simp [colLoad]) (fun j hj=>Or.inl (hjz j hj))
  · let w (j : ix n) := (-v j)%3
    have hw (j : ix n) : w j=1 ∨ w j=2 := by unfold w; rcases hv j with h|h <;> omega
    have hrep' (i : ix n) (hi : i∈R) : opp A i=w := by funext j; unfold opp w; rw [hrep i hi]
    have hzr' (i : ix n) (hi : i∈U) : 2≤zcount (opp A i) := by
      change 2≤zcount (fun j=>(-A i j)%3)
      rw [opp_count_zero (A i) (ha i)]
      exact hzr i hi
    have hzc' (j : ix n) : 1≤zcount (fun i=>opp A i j) := by
      change 1≤zcount (fun i=>(-A i j)%3)
      rw [opp_count_zero (fun i=>A i j) (fun i=>ha i j)]
      exact hzc j
    have hjz' (j : ix n) (hj : j∈J) : 2≤zcount (fun i=>opp A i j) := by
      change 2≤zcount (fun i=>(-A i j)%3)
      rw [opp_count_zero (fun i=>A i j) (fun i=>ha i j)]
      exact hjz j hj
    have hholes' (i : ix n) (hi : i∉R) (hu : i∉U) (j k : ix n)
        (hj : j∉J) (hk : k∉J) (ha0 : opp A i j=0) (ha1 : opp A i k=0) : j=k :=
      hholes i hi hu j k hj hk ((opp_zero_iff A i j (ha i j)).1 ha0) ((opp_zero_iff A i k (ha i k)).1 ha1)
    have hp : 2*((univ.filter fun j : ix n=>w j=2 ∧ j∉J).card)≤n-J.card := by
      have he := complement_support v J hv
      change (univ.filter fun j : ix n=>v j=2 ∧ j∉J).card+
        (univ.filter fun j : ix n=>w j=2 ∧ j∉J).card=n-J.card at he
      omega
    apply within_from_opp A (4*m+3) ha
    exact boost_from_sets (opp A) (fun _ _=>0) m R U J w hn (opp_residues A) (opp_zero_margins A ha hm)
      hh hd hbal hw hrep' hzr' hzc' (by rw [opp_dense A ha]; exact hmaj) hp hholes'
      (by simp) (by simp [rowLoad]) (by simp [colLoad]) (fun j hj=>Or.inl (hjz' j hj))

-- One allzero row, every column has exactly one zero. The forced pair of
-- selected ones pays the otherwise deficient cap on its repair column.
theorem zero_unique_oriented (A : ix n → ix n → ℤ) (m : ℕ)
    (R : Finset (ix n)) (v : ix n → ℤ) (i0 : ix n)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hsize : 8≤n)
    (ha : Residues A) (hm : Margins A 0)
    (hh : 3≤R.card) (hv : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hmaj : allDense A+3≤2*(R.card:ℤ))
    (hzero : ∀ j,A i0 j=0) (hunique : ∀ j,zcount (fun i=>A i j)=1)
    (hsmall : 2*((univ.filter fun j : ix n=>v j=2).card)≤n) :
    Within A (4*m+3) := by
  classical
  have hR0 : i0∉R := by
    intro hi
    have hh := congrFun (hrep i0 hi) i0
    rw [hzero] at hh
    rcases hv i0 with h|h <;> omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<R.card by omega)
  have hsum := hm.1 i
  rw [hrep i hi,count_one_two v (fun j=>by rcases hv j with h|h <;> omega)] at hsum
  have hc := cnt_sum v (fun j=>by rcases hv j with h|h <;> omega)
  have hz : cnt v 0=0 := (row_zero_iff v).2 (fun j=>by rcases hv j with h|h <;> omega)
  have hf : cnt v 2%3=1 := by omega
  have hfn : 0<cnt v 2 := by have hh := cnt_nn v 2; omega
  rw [count_card v 2] at hfn
  have hCp : 0<(univ.filter fun j : ix n=>v j=2).card := by exact_mod_cast hfn
  obtain ⟨j0,hj0⟩ := card_pos.mp hCp
  have hv2 : v j0=2 := (mem_filter.mp hj0).2
  let col := fun i : ix n=>A i j0
  have hc := cnt_sum col (fun i=>ha i j0)
  have hm0 := hm.2 j0
  change (∑ i,col i)%3=0 at hm0
  rw [count_one_two col (fun i=>ha i j0)] at hm0
  have hz : cnt col 0=1 := hunique j0
  have ha2 : 2≤cnt col 1 := by have hh := cnt_nn col 1; omega
  rw [count_card col 1] at ha2
  let W : Finset (ix n) := univ.filter fun i=>A i j0=1
  have hW2 : 2≤W.card := by exact_mod_cast ha2
  have hWpair : ∃ a∈W,∃ b∈W,a≠b := by
    by_contra! he
    have hh := card_le_one.mpr he
    omega
  obtain ⟨a,haW,b,hbW,hab⟩ := hWpair
  have ha1 : A a j0=1 := (mem_filter.mp haW).2
  have hb1 : A b j0=1 := (mem_filter.mp hbW).2
  let U : Finset (ix n) := {i0}
  let J : Finset (ix n) := {j0}
  let H (i j : ix n) := I (i∈({a,b}:Finset (ix n)) ∧ j=j0)
  have hd : Disjoint R U := by simp [U,hR0]
  have hbal : U.card=J.card := by simp [U,J]
  have hzr (i : ix n) (hi : i∈U) : 2≤zcount (A i) := by
    have he : i=i0 := by simpa [U] using hi
    subst i
    unfold zcount
    simp [hzero,I]
    omega
  have hzc (j : ix n) : 1≤zcount (fun i=>A i j) := by rw [hunique]
  have hsmall' : 2*((univ.filter fun j : ix n=>v j=2 ∧ j∉J).card)≤n-J.card := by
    have he : (univ.filter fun j : ix n=>v j=2 ∧ j∉J)=(univ.filter fun j : ix n=>v j=2).erase j0 := by ext j; simp [J,and_comm]
    rw [he,card_erase_of_mem hj0]
    simp [J]
    have hc := card_pos.mpr ⟨j0,hj0⟩
    omega
  have hholes (i : ix n) (hi : i∉R) (hu : i∉U) (j k : ix n)
      (hj : j∉J) (hk : k∉J) (ha0 : A i j=0) (ha1 : A i k=0) : j=k := by
    have hi0 : i≠i0 := by simpa [U] using hu
    have hz2 := zero_count_two (fun i=>A i j) i i0 ha0 (hzero j) hi0
    rw [hunique] at hz2
    omega
  have hH (i j : ix n) : 0≤H i j ∧ H i j≤1 ∧ (H i j≠0 → i∉R ∧ i∉U ∧ j∈J ∧ v j=2 ∧ A i j=1) := by
    refine ⟨(ind_bounds _).1,(ind_bounds _).2,?_⟩
    intro hn
    have he : i∈({a,b}:Finset (ix n)) ∧ j=j0 := by
      by_contra hh
      apply hn
      change I (i∈({a,b}:Finset (ix n)) ∧ j=j0)=0
      exact if_neg hh
    obtain ⟨hi,hj⟩ := he
    subst j
    have h1 : A i j0=1 := by
      simp at hi
      rcases hi with h|h <;> subst i <;> assumption
    have hnr : i∉R := by intro h; have he := congrFun (hrep i h) j0; omega
    have hnu : i∉U := by
      intro h
      have hi0 : i=i0 := by simpa [U] using h
      have hz := hzero j0
      rw [hi0] at h1
      omega
    exact ⟨hnr,hnu,by simp [J],hv2,h1⟩
  have hHr (i : ix n) : rowLoad H i≤1 := by
    unfold rowLoad H
    by_cases hi : i∈({a,b}:Finset (ix n)) <;> simp [I,hi]
  have hHload (j : ix n) : colLoad H j=if j=j0 then 2 else 0 := by
    unfold colLoad H
    by_cases hj : j=j0
    · simp only [hj,and_true,if_true,sum_indicator]
      simp [hab]
    · simp [I,hj]
  exact boost_from_sets A H m R U J v hn ha hm hh hd hbal hv hrep hzr hzc hmaj hsmall' hholes hH hHr
    (fun j=>by rw [hHload]; split <;> omega)
    (fun j hj=>by
      right
      have he : j=j0 := by simpa [J] using hj
      rw [he]
      exact ⟨hv2,by rw [hHload]; simp⟩)

theorem zero_majority (A : ix n → ix n → ℤ) (m : ℕ) (i0 : ix n)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hsize : 8≤n)
    (ha : Residues A) (hm : Margins A 0)
    (hzero : ∀ j,A i0 j=0) (hM : Majority A) : Within A (4*m+3) := by
  classical
  obtain ⟨c,hc,hf,h3,hd⟩ := hM
  let v := word c
  let R : Finset (ix n) := univ.filter fun i=>repeated (A i) c
  have he : repeatCount A (fun _=>1) c=(R.card:ℤ) := by
    unfold repeatCount
    rw [←sum_indicator]
    apply sum_congr rfl
    intro i _
    simp [R]
  rw [he] at h3 hd
  have hh : 3≤R.card := by exact_mod_cast h3
  have hv (j : ix n) : v j=1 ∨ v j=2 := by unfold v word; split <;> omega
  have hrep (i : ix n) (hi : i∈R) : A i=v := by funext j; exact (mem_filter.mp hi).2 j
  have hzc (j : ix n) : 1≤zcount (fun i=>A i j) := zero_count_one _ i0 (hzero j)
  by_cases hmulti : ∃ j,2≤zcount (fun i=>A i j)
  · obtain ⟨U,J,hdis,hbal,hzr,hjz,hholes⟩ := repair_sets A R v i0 hsize hv hrep hzero hmulti
    exact boost_both_signs A m R U J v hn ha hm hh hdis hbal hv hrep hzr hzc hd hholes hjz
  · have huniq (j : ix n) : zcount (fun i=>A i j)=1 := by
      have h := hzc j
      by_contra hne
      exact hmulti ⟨j,by omega⟩
    by_cases hsmall : 2*((univ.filter fun j : ix n=>v j=2).card)≤n
    · exact zero_unique_oriented A m R v i0 hn hsize ha hm hh hv hrep hd hzero huniq hsmall
    · let w (j : ix n) := (-v j)%3
      have hw (j : ix n) : w j=1 ∨ w j=2 := by unfold w; rcases hv j with h|h <;> omega
      have hrep' (i : ix n) (hi : i∈R) : opp A i=w := by funext j; unfold opp w; rw [hrep i hi]
      have huniq' (j : ix n) : zcount (fun i=>opp A i j)=1 := by
        change zcount (fun i=>(-A i j)%3)=1
        rw [opp_count_zero (fun i=>A i j) (fun i=>ha i j),huniq]
      have hp : 2*((univ.filter fun j : ix n=>w j=2).card)≤n := by
        have he := complement_support v ∅ hv
        simp at he
        change (univ.filter fun j : ix n=>v j=2).card+(univ.filter fun j : ix n=>w j=2).card=n at he
        omega
      exact within_from_opp A (4*m+3) ha (zero_unique_oriented (opp A) m R w i0 hn hsize
        (opp_residues A) (opp_zero_margins A ha hm) hh hw hrep' (by rw [opp_dense A ha]; exact hd)
        (fun j=>by unfold opp; rw [hzero]; decide) huniq' hp)

theorem zero_line_construction (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hsize : 8≤n)
    (ha : Residues A) (hm : Margins A 0) (hz : ZeroLine A) : Within A (4*m+3) := by
  have row (B : ix n → ix n → ℤ) (hb : Residues B) (hmb : Margins B 0)
      (i : ix n) (hi : ∀ j,B i j=0) : Within B (4*m+3) := by
    rcases zero_row_centered_or_majority B m hn hb hmb.1 hmb.2 i hi with h|h
    · exact ⟨2*m+1,2*m+1,by omega,h⟩
    · exact zero_majority B m i hn hsize hb hmb hi h
  rcases hz with ⟨i,hi⟩|⟨j,hj⟩
  · exact row A ha hm i hi
  · have h := row (Tr A) (fun i j=>ha j i) ⟨hm.2,hm.1⟩ j hj
    exact within_transpose (Tr A) (4*m+3) (fun i j=>ha j i) h

end MyersonSupportZeroBoost

namespace MyersonSupportShiftOne
open Finset BigOperators MyersonSupportReserveCut MyersonSupportConcreteReserve MyersonSupportBAssembly
variable {n : ℕ}

@[expose] public def Allowed (A : ix n → ix n → ℤ) (i j : ix n) : Prop :=
  A i j≠0 ∨ ((∃ j', j'≠j ∧ A i j'=0) ∧ (∃ i', i'≠i ∧ A i' j=0))

public theorem allowed_matching (A : ix n → ix n → ℤ)
    (hR : ∀ i, ∃ j,A i j≠0) (hC : ∀ j, ∃ i,A i j≠0) :
    ∃ σ : Equiv.Perm (ix n), ∀ i, Allowed A i (σ i) := by
  classical
  let t (i : ix n) := univ.filter (Allowed A i)
  have hall (S : Finset (ix n)) : S.card ≤ (S.biUnion t).card := by
    by_contra! h
    let N := S.biUnion t
    have hN : N.card < S.card := h
    have hSn : S.card ≤ n := by simpa using card_le_card (subset_univ S)
    have hne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨i0,hi0⟩ := hne
    have hNc : (univ \ N).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
      omega
    obtain ⟨j0,hj0⟩ := hNc
    have hjN : j0∉N := (mem_sdiff.mp hj0).2
    have hforb (i : ix n) (hi : i∈S) : ¬Allowed A i j0 := by
      intro ha
      apply hjN
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    have hz (i : ix n) (hi : i∈S) : A i j0=0 := by
      by_contra hh
      exact hforb i hi (Or.inl hh)
    obtain ⟨j,hj⟩ := hR i0
    have hjmem : j∈N := mem_biUnion.mpr ⟨i0,hi0,mem_filter.mpr ⟨mem_univ _,Or.inl hj⟩⟩
    have hpos : 0<N.card := card_pos.mpr ⟨j,hjmem⟩
    have hother : ∃ i1∈S, i1≠i0 := by
      by_contra! hh
      have hsub : S ⊆ {i0} := fun i hi => by simpa using hh i hi
      have hcard := card_le_card hsub
      simp at hcard
      omega
    obtain ⟨i1,hi1,hne1⟩ := hother
    have hrow (j : ix n) (hj : j≠j0) : A i0 j≠0 := by
      intro hzero
      exact hforb i0 hi0 (Or.inr ⟨⟨j,hj,hzero⟩,⟨i1,hne1,hz i1 hi1⟩⟩)
    have hsub : univ.erase j0 ⊆ N := by
      intro j hj
      have hn := (mem_erase.mp hj).1
      exact mem_biUnion.mpr ⟨i0,hi0,mem_filter.mpr ⟨mem_univ _,Or.inl (hrow j hn)⟩⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem (mem_univ j0),card_univ,Fintype.card_fin] at hcard
    have hSall : S=univ := by
      apply eq_of_subset_of_card_le (subset_univ S)
      rw [card_univ,Fintype.card_fin]
      omega
    obtain ⟨i,hi⟩ := hC j0
    exact hi (hz i (by rw [hSall]; exact mem_univ _))
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let σ := Equiv.ofBijective f ⟨hf,(Finite.injective_iff_surjective).mp hf⟩
  exact ⟨σ,fun i => (mem_filter.mp (hmem i)).2⟩

public theorem cnt_nonneg_line (c : ix n → Fin 3) (k : Fin 3) : 0≤MyersonSupport.lineCount c k :=
  sum_nonneg (fun i _ => by split <;> norm_num)

-- Exact one-line rounding, allowing the unit shift on one cell only.
theorem shifted_profile_cap (v : ix n → ℤ) (w X : ix n → ℤ) (m : ℕ)
    (hn : n=3*m+2) (hv : ∀ i,0≤v i ∧ v i≤2)
    (hw : ∀ i,w i=0 ∨ w i=1) (hs : ∑ i,w i=1)
    (havoid : ∀ i, v i=0 → w i=1 → ∃ j,j≠i ∧ v j=0)
    (hx : ∀ i,X i=0 ∨ X i=1)
    (hline : ∑ i,(MyersonSupport.low01 (MyersonSupport.cat3 (v i))+3*X i)=1)
    (hround : ∀ k : Fin 3,
      (let g : ℚ := (∑ i, if MyersonSupport.cat3 (v i)=k then
          ((w i:ℚ)-(MyersonSupport.low01 (MyersonSupport.cat3 (v i)):ℚ))/3 else 0)
       g-1 < (MyersonSupport.upperCount (fun i => MyersonSupport.cat3 (v i)) X k:ℚ) ∧
       (MyersonSupport.upperCount (fun i => MyersonSupport.cat3 (v i)) X k:ℚ)<g+1)) :
    ∑ i,max (MyersonSupport.low01 (MyersonSupport.cat3 (v i))+3*X i) 0 ≤ (2*m+2:ℤ) := by
  classical
  let c (i : ix n) := MyersonSupport.cat3 (v i)
  let k := MyersonSupport.lineCount c
  let x := MyersonSupport.upperCount c X
  let a (b : Fin 3) : ℤ := ∑ i, if c i=b then w i else 0
  have hK : k 0+k 1+k 2=(n:ℤ) := by
    have hh := MyersonSupport.line_count_total c
    simpa only [MyersonSupport.fin3_sum,Fintype.card_fin,k] using hh
  have hA : ∀ b, 0≤a b ∧ a b≤1 := by
    intro b
    constructor
    · exact sum_nonneg (fun i _ => by have hh := hw i; split <;> omega)
    · rw [←hs]
      apply sum_le_sum
      intro i _
      have hh := hw i
      split <;> omega
  have haSum : a 0+a 1+a 2=1 := by
    have hh := MyersonSupport.sum_category c w
    simpa only [MyersonSupport.fin3_sum,a,hs] using hh
  have hcnt : ∀ i, c i=0 ↔ v i=0 := by
    intro i
    have h := MyersonSupport.cat3_val (v i)
    have hi := hv i
    constructor
    · intro hh
      change MyersonSupport.cat3 (v i)=0 at hh
      rw [hh] at h
      norm_num at h
      omega
    · intro hh
      simp [c,hh,MyersonSupport.cat3]
  have havoid' : k 0=1 → a 0=0 := by
    intro hk
    apply sum_eq_zero
    intro i _
    by_cases hi : c i=0
    · have hz := (hcnt i).1 hi
      have hw0 := hw i
      rcases hw0 with hw0|hw1
      · simp [a,hi,hw0]
      · obtain ⟨j,hji,hj⟩ := havoid i hz hw1
        have hj0 := (hcnt j).2 hj
        have htwo : 2≤k 0 := by
          calc
            2 = ∑ p∈({i,j}:Finset (ix n)), (if c p=0 then (1:ℤ) else 0) := by rw [sum_insert (by simpa using Ne.symm hji),sum_singleton]; simp [hi,hj0]
            _ ≤ k 0 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => by split <;> norm_num)
        omega
    · simp [hi]
  have hfrac (b : Fin 3) :
      (∑ i, if c i=b then ((w i:ℚ)-(MyersonSupport.low01 (c i):ℚ))/3 else 0) =
      ((a b:ℚ)-(MyersonSupport.low01 b:ℚ)*(k b:ℚ))/3 := by
    have hdiv (i : ix n) : (if c i=b then ((w i:ℚ)-(MyersonSupport.low01 (c i):ℚ))/3 else 0)=(if c i=b then (w i:ℚ)-(MyersonSupport.low01 (c i):ℚ) else 0)/3 := by by_cases h : c i=b <;> simp [h]
    simp_rw [hdiv]
    simp only [div_eq_mul_inv,←sum_mul]
    have hterm (i : ix n) : (if c i=b then (w i:ℚ)-(MyersonSupport.low01 (c i):ℚ) else 0)=
        (if c i=b then (w i:ℚ) else 0)-(MyersonSupport.low01 b:ℚ)*(if c i=b then 1 else 0) := by
      by_cases hh : c i=b <;> simp [hh]
    simp only [hterm,sum_sub_distrib,←mul_sum,a,k,MyersonSupport.lineCount]
    push_cast
    ring
  have hround' (b : Fin 3) :
      ((a b:ℚ)-(MyersonSupport.low01 b:ℚ)*(k b:ℚ))/3-1 < (x b:ℚ) ∧
      (x b:ℚ)<((a b:ℚ)-(MyersonSupport.low01 b:ℚ)*(k b:ℚ))/3+1 := by
    have hh := hround b
    change (∑ i, if c i=b then ((w i:ℚ)-(MyersonSupport.low01 (c i):ℚ))/3 else 0)-1 < (x b:ℚ) ∧
      (x b:ℚ)<(∑ i, if c i=b then ((w i:ℚ)-(MyersonSupport.low01 (c i):ℚ))/3 else 0)+1 at hh
    rwa [hfrac] at hh
  have h0 := hround' 0
  have h1 := hround' 1
  have h2 := hround' 2
  norm_num [MyersonSupport.low01] at h0 h1 h2
  have he0 : 3*x 0<a 0+3 := by
    have hh : (3:ℚ)*(x 0:ℚ)<(a 0:ℚ)+3 := by linarith [h0.2]
    exact_mod_cast hh
  have he1 : 2*k 1+a 1-3<3*x 1 := by
    have hh : (2:ℚ)*(k 1:ℚ)+(a 1:ℚ)-3<3*(x 1:ℚ) := by linarith [h1.1]
    exact_mod_cast hh
  have he2 : 3*x 2<k 2+a 2+3 := by
    have hh : (3:ℚ)*(x 2:ℚ)<(k 2:ℚ)+(a 2:ℚ)+3 := by linarith [h2.2]
    exact_mod_cast hh
  have hk0 := cnt_nonneg_line c 0
  have hk1 := cnt_nonneg_line c 1
  have hk2 := cnt_nonneg_line c 2
  have hx0 := MyersonSupport.line_count_bounds c X hx 0
  have hx1 := MyersonSupport.line_count_bounds c X hx 1
  have hx2 := MyersonSupport.line_count_bounds c X hx 2
  have hp := MyersonSupport.profiles01 c X hx
  change (∑ i,(MyersonSupport.low01 (c i)+3*X i))=3*(x 0+x 1+x 2)-2*k 1-k 2 ∧
    (∑ i,max (MyersonSupport.low01 (c i)+3*X i) 0)=3*x 0+x 1+2*x 2 at hp
  change (∑ i,(MyersonSupport.low01 (c i)+3*X i))=1 at hline
  change (∑ i,max (MyersonSupport.low01 (c i)+3*X i) 0)≤(2*m+2:ℤ)
  rw [hp.2]
  rw [hline] at hp
  have hkn : (n:ℤ)=3*(m:ℤ)+2 := by exact_mod_cast hn
  change 0≤k 0 at hk0
  change 0≤k 1 at hk1
  change 0≤k 2 at hk2
  change 0≤x 0 ∧ x 0≤k 0 at hx0
  change 0≤x 1 ∧ x 1≤k 1 at hx1
  change 0≤x 2 ∧ x 2≤k 2 at hx2
  have ha0 := hA 0
  have ha1 := hA 1
  have ha2 := hA 2
  by_cases h : k 0=1
  · have hh := havoid' h
    omega
  · omega

theorem nonzero_classB (m : ℕ) (A : ix (3*m+2) → ix (3*m+2) → ℤ)
    (ha : Residues A) (hm : Margins A 1) : Within A (4*m+3) := by
  classical
  have row_nz (i : ix (3*m+2)) : ∃ j,A i j≠0 := by
    by_contra! h
    have hh := hm.1 i
    simp [h] at hh
  have col_nz (j : ix (3*m+2)) : ∃ i,A i j≠0 := by
    by_contra! h
    have hh := hm.2 j
    simp [h] at hh
  obtain ⟨σ,hσ⟩ := allowed_matching A row_nz col_nz
  let W := MyersonSupport.entry σ
  let c (i j : ix (3*m+2)) := MyersonSupport.cat3 (A i j)
  let L := MyersonSupport.low01
  let F (i j : ix (3*m+2)) : ℤ := W i j-L (c i j)
  let f (i j : ix (3*m+2)) : ℚ := (F i j:ℚ)/3
  have hW (i j : ix (3*m+2)) : W i j=0 ∨ W i j=1 := by unfold W MyersonSupport.entry; split <;> simp
  have hlow (i j : ix (3*m+2)) : L (c i j)%3=A i j%3 := by
    have hh : ((c i j).val:ℤ)=A i j%3 := MyersonSupport.cat3_val (A i j)
    rcases MyersonSupport.fin3_cases (c i j) with h|h|h <;> rw [h] at hh ⊢ <;> norm_num [L,MyersonSupport.low01] at hh ⊢ <;> omega
  have hf (i j : ix (3*m+2)) : 0≤f i j ∧ f i j≤1 := by
    have hw := hW i j
    rcases MyersonSupport.fin3_cases (c i j) with h|h|h <;> rcases hw with hw|hw <;> simp [f,F,L,h,hw,MyersonSupport.low01] <;> norm_num
  let r (i : ix (3*m+2)) : ℤ := (1-∑ j,L (c i j))/3
  let s (j : ix (3*m+2)) : ℤ := (1-∑ i,L (c i j))/3
  have hrd (i : ix (3*m+2)) : 3*r i=1-∑ j,L (c i j) := by
    have hh := MyersonSupport.sum_mod_three (fun j=>L (c i j)) (A i) (hlow i)
    have hr := hm.1 i
    dsimp [r]
    omega
  have hsd (j : ix (3*m+2)) : 3*s j=1-∑ i,L (c i j) := by
    have hh := MyersonSupport.sum_mod_three (fun i=>L (c i j)) (fun i=>A i j) (fun i=>hlow i j)
    have hc := hm.2 j
    dsimp [s]
    omega
  have hr (i : ix (3*m+2)) : ∑ j,f i j=(r i:ℚ) := by
    have he : (∑ j,F i j)=3*r i := by
      simp only [F,sum_sub_distrib,W,MyersonSupport.entry_row]
      have hh := hrd i
      omega
    simp only [f,div_eq_mul_inv,←sum_mul]
    have hh : (∑ j,(F i j:ℚ))=3*(r i:ℚ) := by exact_mod_cast he
    rw [hh]
    ring
  have hc (j : ix (3*m+2)) : ∑ i,f i j=(s j:ℚ) := by
    have he : (∑ i,F i j)=3*s j := by
      simp only [F,sum_sub_distrib,W,MyersonSupport.entry_col]
      have hh := hsd j
      omega
    simp only [f,div_eq_mul_inv,←sum_mul]
    have hh : (∑ i,(F i j:ℚ))=3*(s j:ℚ) := by exact_mod_cast he
    rw [hh]
    ring
  let rn (i : ix (3*m+2)) (k : Fin 3) : ℤ := ∑ j, if c i j=k then F i j else 0
  let cn (j : ix (3*m+2)) (k : Fin 3) : ℤ := ∑ i, if c i j=k then F i j else 0
  have hrf (i : ix (3*m+2)) (k : Fin 3) : (∑ j, if c i j=k then f i j else 0)=(rn i k:ℚ)/3 := by
    have he (j : ix (3*m+2)) : (if c i j=k then f i j else 0)=(if c i j=k then (F i j:ℚ) else 0)/3 := by by_cases h : c i j=k <;> simp [f,h]
    simp only [he,div_eq_mul_inv,←sum_mul]
    congr 1
    simp only [rn,Int.cast_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : c i j=k <;> simp [f,h]
  have hcf (j : ix (3*m+2)) (k : Fin 3) : (∑ i, if c i j=k then f i j else 0)=(cn j k:ℚ)/3 := by
    have he (i : ix (3*m+2)) : (if c i j=k then f i j else 0)=(if c i j=k then (F i j:ℚ) else 0)/3 := by by_cases h : c i j=k <;> simp [f,h]
    simp only [he,div_eq_mul_inv,←sum_mul]
    congr 1
    simp only [cn,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : c i j=k <;> simp [f,h]
  have hrl (i : ix (3*m+2)) (k : Fin 3) :
      ((rn i k/3:ℤ):ℚ)≤(∑ j, if c i j=k then f i j else 0) ∧
      (∑ j, if c i j=k then f i j else 0)≤((rn i k/3:ℤ):ℚ)+1 := by
    rw [hrf]
    have hh := MyersonSupport.quotient_bracket (rn i k) 3 (by norm_num)
    exact ⟨hh.1,hh.2.le⟩
  have hcl (j : ix (3*m+2)) (k : Fin 3) :
      ((cn j k/3:ℤ):ℚ)≤(∑ i, if c i j=k then f i j else 0) ∧
      (∑ i, if c i j=k then f i j else 0)≤((cn j k/3:ℤ):ℚ)+1 := by
    rw [hcf]
    have hh := MyersonSupport.quotient_bracket (cn j k) 3 (by norm_num)
    exact ⟨hh.1,hh.2.le⟩
  obtain ⟨X,hX,hX0,hX1,hXr,hXc,hXl,hXh⟩ :=
    MyersonSupport.category_round c f r s (fun i k=>rn i k/3) (fun j k=>cn j k/3) hf hr hc hrl hcl
  let B (i j : ix (3*m+2)) := L (c i j)+3*X i j
  have hBr (i : ix (3*m+2)) : ∑ j,B i j=1 := by
    simp only [B,sum_add_distrib,←mul_sum,hXr]
    have hh := hrd i
    omega
  have hBc (j : ix (3*m+2)) : ∑ i,B i j=1 := by
    simp only [B,sum_add_distrib,←mul_sum,hXc]
    have hh := hsd j
    omega
  have hpr (i : ix (3*m+2)) : ∑ j,max (B i j) 0≤(2*m+2:ℤ) := by
    refine shifted_profile_cap (A i) (W i) (X i) m rfl (ha i) (hW i) (MyersonSupport.entry_row σ i) ?_ (hX i) (hBr i) ?_
    · intro j hj hw
      have he : σ i=j := by by_contra h; simp [W,MyersonSupport.entry,h] at hw
      have hh := hσ i
      rw [he] at hh
      exact (hh.resolve_left (by simp [hj])).1
    · intro k
      have hh := MyersonSupport.quotient_bracket (rn i k) 3 (by norm_num)
      have hb := hXl i k
      dsimp only at hb
      have he := MyersonSupport.bracket_error (MyersonSupport.upperCount (c i) (X i) k) (rn i k/3) ((rn i k:ℚ)/3) hh hb.1 (by intro h; apply hb.2.1; rw [hrf]; exact h)
      rw [←hrf] at he
      simpa only [f,F,L,c,Int.cast_sub] using he
  have hpc (j : ix (3*m+2)) : ∑ i,max (B i j) 0≤(2*m+2:ℤ) := by
    refine shifted_profile_cap (fun i=>A i j) (fun i=>W i j) (fun i=>X i j) m rfl (fun i=>ha i j) (fun i=>hW i j) (MyersonSupport.entry_col σ j) ?_ (fun i=>hX i j) (hBc j) ?_
    · intro i hi hw
      have he : σ i=j := by by_contra h; simp [W,MyersonSupport.entry,h] at hw
      have hh := hσ i
      rw [he] at hh
      exact (hh.resolve_left (by simp [hi])).2
    · intro k
      have hh := MyersonSupport.quotient_bracket (cn j k) 3 (by norm_num)
      have hb := hXh j k
      dsimp only at hb
      have he := MyersonSupport.bracket_error (MyersonSupport.upperCount (fun i=>c i j) (fun i=>X i j) k) (cn j k/3) ((cn j k:ℚ)/3) hh hb.1 (by intro h; apply hb.2.1; rw [hcf]; exact h)
      rw [←hcf] at he
      simpa only [f,F,L,c,Int.cast_sub] using he
  obtain ⟨P,Q,hP,hQ,hrep⟩ := MyersonSupport.padded_lift_decompose B 1 (2*m+2) (2*m+1)
      (by push_cast; ring) hBr hBc (by push_cast; exact hpr) (by push_cast; exact hpc)
  refine ⟨2*m+2,2*m+1,by omega,P,Q,hP,hQ,fun i j=>?_⟩
  have he := hrep i j
  change MyersonSupport.countEntry P i j-MyersonSupport.countEntry Q i j=B i j at he
  have hl := hlow i j
  have hv := ha i j
  unfold B at he
  omega
end MyersonSupportShiftOne

namespace MyersonSupportShiftOne
open Finset BigOperators MyersonSupportReserveCut MyersonSupportConcreteReserve MyersonSupportBAssembly
variable {n : ℕ}

theorem canonical_size (A : ix n → ix n → ℤ) (h : Canonical A) : 12≤(n:ℤ) := by
  classical
  obtain ⟨r,c,u,v,h1,h2,hJ,hR,hf,hF,hhit⟩ := h
  have hrep := h1.2.2.2.2.2.2.1
  have hbound : repeatCount A r c≤(n:ℤ) := by
    unfold repeatCount
    calc
      _ ≤ ∑ i : ix n, (1:ℤ) := sum_le_sum (fun i _ => (ind_bounds _).2)
      _ = _ := by simp
  omega

theorem classB_two_constructions (m : ℕ) (hm : 2≤m)
    (hzero : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ, Residues A → Margins A 0 → ZeroLine A → Within A (4*m+3))
    (hnested : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ, Residues A → Margins A 0 → Canonical A → Within A (4*m+3))
    (A : ix (3*m+2) → ix (3*m+2) → ℤ) (ha : Residues A) (hsm : ∃ s, Margins A s) :
    Within A (4*m+3) := by
  obtain ⟨s,hs⟩ := hsm
  have hs0 := hs.1 (⟨0,by omega⟩ : ix (3*m+2))
  have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hcases with h|h|h
  · rw [h] at hs
    exact zero_common_from_two_constructions A m (by push_cast; ring) (by omega) ha hs hzero hnested
  · rw [h] at hs
    exact nonzero_classB m A ha hs
  · rw [h] at hs
    have neg_margin (v : ix (3*m+2) → ℤ) (hv : ∀ i, 0≤v i ∧ v i≤2)
        (h : (∑ i,v i)%3=2) : (∑ i,(-v i)%3)%3=1 := by
      have he (i : ix (3*m+2)) : v i+(-v i)%3=3*I (v i≠0) := by
        have hi := hv i
        have hh : v i=0 ∨ v i=1 ∨ v i=2 := by omega
        rcases hh with hh|hh|hh <;> norm_num [I,hh]
      have he' : (∑ i,v i)+(∑ i,(-v i)%3)=3*∑ i,I (v i≠0) := by
        rw [←sum_add_distrib,mul_sum]
        exact sum_congr rfl (fun i _ => he i)
      omega
    have hn : Margins (opp A) 1 := ⟨fun i => neg_margin (A i) (ha i) (hs.1 i),
      fun j => neg_margin (fun i => A i j) (fun i => ha i j) (hs.2 j)⟩
    exact within_from_opp A (4*m+3) ha (nonzero_classB m (opp A) (opp_residues A) hn)

theorem classB_small_zero_only (m : ℕ) (hm : 2≤m) (hsmall : m≤3)
    (hzero : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ, Residues A → Margins A 0 → ZeroLine A → Within A (4*m+3))
    (A : ix (3*m+2) → ix (3*m+2) → ℤ) (ha : Residues A) (hsm : ∃ s, Margins A s) :
    Within A (4*m+3) := by
  apply classB_two_constructions m hm hzero _ A ha hsm
  intro B hB hM hCan
  have hh := canonical_size B hCan
  omega

theorem field_upper_from_two_constructions (m : ℕ) (hm : 2≤m)
    (hzero : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ, Residues A → Margins A 0 → ZeroLine A → Within A (4*m+3))
    (hnested : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ, Residues A → Margins A 0 → Canonical A → Within A (4*m+3))
    (A : ix (3*m+2) → ix (3*m+2) → ZMod 3) (ha : MyersonSupport.SemiMagicF3 A) :
    ∃ S : Finset (Equiv.Perm (ix (3*m+2))), ∃ c : Equiv.Perm (ix (3*m+2)) → ZMod 3,
      S.card ≤ 4*m+3 ∧ (∀ σ∈S,c σ≠0) ∧
      ∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0) := by
  obtain ⟨B,⟨s,hr,hc⟩,hcast⟩ := MyersonSupport.field_integer_lift A ha
  let C (i j : ix (3*m+2)) := B i j%3
  have hC : Residues C := fun i j => by unfold C; omega
  have hmC : Margins C s := by
    constructor
    · intro i
      have he := MyersonSupport.sum_mod_three (C i) (B i) (fun j => by unfold C; omega)
      exact he.trans (hr i)
    · intro j
      have he := MyersonSupport.sum_mod_three (fun i => C i j) (fun i => B i j) (fun i => by unfold C; omega)
      exact he.trans (hc j)
  obtain ⟨P,Q,hK,L,R,hL,hR,hrep⟩ := classB_two_constructions m hm hzero hnested C hC ⟨s,hmC⟩
  have hrepB : MyersonSupport.Represents3 B L R := by
    intro i j
    exact hrep i j
  obtain ⟨S,c,hcard,hc0,hS⟩ := MyersonSupport.signed_to_field_support A B hcast L R hrepB
  exact ⟨S,c,by omega,hc0,hS⟩

end MyersonSupportShiftOne
open Finset
namespace MyersonSupportWorkerB
open MyersonSupport
variable {I : Type*} [Fintype I] [DecidableEq I]

public theorem split_support (S : Finset (Equiv.Perm I)) (c : Equiv.Perm I → ZMod 3)
    (hc : ∀ σ∈S,c σ≠0) :
    ∃ L R : List (Equiv.Perm I), L.length+R.length = S.card ∧
      ∀ i j, ((countEntry L i j-countEntry R i j:ℤ):ZMod 3) =
        ∑ σ∈S,c σ*(if σ i=j then 1 else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],[],by simp,by simp [countEntry]⟩
  | @insert a S ha ih =>
    have hca := hc a (mem_insert_self _ _)
    obtain ⟨L,R,hlen,hrep⟩ := ih (fun σ hσ => hc σ (mem_insert_of_mem hσ))
    have hcases : c a = 1 ∨ c a = -1 := by
      have h : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
      exact h _ hca
    have he (i j : I) : (entry a i j:ZMod 3) = (if a i=j then 1 else 0) := by
      by_cases h : a i=j <;> simp [entry,h]
    rcases hcases with h|h
    · refine ⟨a::L,R,?_,?_⟩
      · simp [ha,← hlen]; omega
      · intro i j
        rw [sum_insert ha,h,one_mul,← hrep i j]
        simp only [countEntry,List.map_cons,List.sum_cons] 
        push_cast
        rw [← he i j]
        simp [sub_eq_add_neg,add_assoc]
    · refine ⟨L,a::R,?_,?_⟩
      · simp [ha,← hlen]; omega
      · intro i j
        rw [sum_insert ha,h,← hrep i j]
        simp only [countEntry,List.map_cons,List.sum_cons]
        push_cast
        rw [← he i j]
        simp [sub_eq_add_neg,add_assoc,add_left_comm,add_comm]

public theorem field_lower (n : ℕ) (hn : 6 ≤ n) :
    ∃ A : Fin n → Fin n → ZMod 3, SemiMagicF3 A ∧
      ∀ (S : Finset (Equiv.Perm (Fin n))) (c : Equiv.Perm (Fin n) → ZMod 3),
        (∀ σ∈S,c σ≠0) →
        (∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0)) →
        (4*n+2)/3 ≤ S.card := by
  obtain ⟨B,⟨s,hr,hcol⟩,hlower⟩ := lower_all n hn
  let A (i j : Fin n) : ZMod 3 := B i j
  refine ⟨A,⟨(s:ZMod 3),?_,?_⟩,?_⟩
  · intro i
    change (∑ j,(B i j:ZMod 3)) = (s:ZMod 3)
    rw [← Int.cast_sum]
    apply (ZMod.intCast_eq_intCast_iff' _ _ 3).mpr
    change (∑ j, B i j) % (3:ℤ) = s % 3
    have hs := hr i
    omega
  · intro j
    change (∑ i,(B i j:ZMod 3)) = (s:ZMod 3)
    rw [← Int.cast_sum]
    apply (ZMod.intCast_eq_intCast_iff' _ _ 3).mpr
    change (∑ i, B i j) % (3:ℤ) = s % 3
    have hs := hcol j
    omega
  · intro S c hc hrep
    obtain ⟨L,R,hlen,hLR⟩ := split_support S c hc
    rw [← hlen]
    apply hlower L R
    intro i j
    apply (ZMod.intCast_eq_intCast_iff' _ _ 3).mp
    exact (hLR i j).trans (hrep i j).symm

end MyersonSupportWorkerB

namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly
variable {n : ℕ}

-- If the small defect is attained on its first arm, the outside
-- disagreement is paid at a rate of at most two per unit of defect.
theorem outside_disagreement (a c : ix n → ℤ)
    (ha : ∀ j,0≤a j ∧ a j≤2) (hc : ∀ j,c j=0 ∨ c j=2)
    (hsmall : defect a c < (∑ j,raw (a j) 2 (c j))+1) :
    (∑ j,I (c j≠2 ∧ a j≠1))≤2*defect a c := by
  have hh : (∑ j,I (c j≠2 ∧ a j≠1)) ≤
      (∑ j,raw (a j) 1 (c j))+zcount a := by
    unfold zcount
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h := ha j
    have e : a j=0 ∨ a j=1 ∨ a j=2 := by omega
    rcases e with e|e|e <;> rcases hc j with d|d <;> norm_num [I,raw,e,d]
  have hz : 0≤zcount a := sum_nonneg (fun j _=>(ind_bounds _).1)
  have hw := (k_w _ hz).2.2.2.1
  have hraw : 0≤∑ j,raw (a j) 1 (c j) := sum_nonneg (fun j _=>raw_nn _ _ _)
  unfold defect at hsmall ⊢
  omega

theorem indicator_pair (a : ix n → ℤ) (x : ℤ) (i k : ix n)
    (hi : a i=x) (hk : a k=x) (hne : i≠k) :
    2≤cnt a x := by
  classical
  have h : (∑ j,(I (j=i)+I (j=k)))≤cnt a x := by
    unfold cnt
    apply sum_le_sum
    intro j _
    by_cases h1 : j=i
    · subst j
      simp [I,hi,hne]
    · by_cases h2 : j=k
      · subst j
        simp [I,hk,h1]
      · simp [I,h1,h2]
        exact (ind_bounds (a j=x)).1
  rw [sum_add_distrib] at h
  simpa [I] using h

-- Actual canonical small-size consequence: no n14, and n17 has
-- at least fifteen nonexceptional ordinary rows.
theorem canonical_small_data (A : ix n → ix n → ℤ)
    (hn : n=14 ∨ n=17) (ha : Residues A) (hm : Margins A 0)
    (r c u v : ix n → ℤ)
    (h1 : WeakCert A r c) (h2 : WeakCert (Tr (opp A)) u v)
    (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2)
    (hf : 4≤cnt c 2)
    (hhit : hitCount A c v≤repeatCount (Tr (opp A)) u v-3*cnt v 2+1) :
    n=17 ∧ 15≤repeatCount A r c ∧
      ∃ tau, v tau=2 ∧ r tau≠0 ∧ (∀ i,i≠tau→v i≠2) ∧ 4≤defect (A tau) c := by
  classical
  have hc := h1.2.1
  have he := h1.2.2.1
  have hg := h1.2.2.2.2.2.1
  have hrep := h1.2.2.2.2.2.2.1
  have hle := repeatCount_le_size A r c
  have hfmod := h1.2.2.2.2.1
  have hn' : (n:ℤ)=14 ∨ (n:ℤ)=17 := by rcases hn with e|e <;> simp [e]
  have hf4 : cnt c 2=4 := by omega
  let Jp (j : ix n) := u j≠0 ∧ repeated (Tr (opp A) j) v
  have hJsum : repeatCount (Tr (opp A)) u v≤cnt c 2 := by
    unfold repeatCount cnt
    apply sum_le_sum
    intro j _
    by_cases hj : Jp j
    · have e := hJ j hj
      simp [Jp] at hj
      simp [I,hj,e]
    · have e : ¬(u j≠0 ∧ repeated (Tr (opp A) j) v) := hj
      simp [I,e]
      exact (ind_bounds (c j=2)).1
  have hs := h2.2.2.2.1
  have hsmod := h2.2.2.2.2.1
  have hj := h2.2.2.2.2.2.2.1
  have hs1 : cnt v 2=1 := by omega
  have htau : ∃ i,v i=2 := by
    by_contra h
    push_neg at h
    have e : cnt v 2=0 := by simp [cnt,I,h]
    omega
  obtain ⟨tau,htau⟩ := htau
  have huniq (i : ix n) (hi : i≠tau) : v i≠2 := by
    intro e
    have := indicator_pair v 2 i tau e htau hi
    omega
  have hval (i j : ix n) (hjp : Jp j) : A i j=if v i=2 then 1 else 2 := by
    have h := hjp.2 i
    change (-A i j)%3=word v i at h
    have e := ha i j
    unfold word at h
    by_cases e : v i=2 <;> simp [e] at h ⊢ <;> omega
  let D : ℤ := ∑ j,I (c j≠2 ∧ A tau j=0)
  have hD : (n:ℤ)-6≤D := by
    have hsum : (∑ j,(I (c j=2)+I (c j≠2 ∧ A tau j=0)+
        I (c j≠2 ∧ ∃ i,v i=2 ∧ A i j≠0)))≥(n:ℤ) := by
      calc
        _ ≥ ∑ _j : ix n,(1:ℤ) := by
          apply sum_le_sum
          intro j _
          by_cases e : c j=2
          · simp [I,e]
          · by_cases h0 : A tau j=0
            · simpa [I,e,h0] using (ind_bounds (∃ i,v i=2 ∧ A i j≠0)).1
            · have hhit' : ∃ i,v i=2 ∧ A i j≠0 := ⟨tau,htau,h0⟩
              simp [I,e,h0,hhit']
        _ = _ := by simp
    rw [sum_add_distrib,sum_add_distrib] at hsum
    change cnt c 2+D+hitCount A c v≥(n:ℤ) at hsum
    omega
  have hz : D≤zcount (A tau) := by
    unfold D zcount
    apply sum_le_sum
    intro j _
    by_cases e : c j≠2 <;> by_cases d : A tau j=0 <;> simp [I,e,d]
  have hgtau : 4≤defect (A tau) c := by
    have hfirst : repeatCount (Tr (opp A)) u v≤∑ j,raw (A tau j) 1 (c j) := by
      unfold repeatCount
      apply sum_le_sum
      intro j _
      by_cases e : Jp j
      · have h := hval tau j e
        have hC := hJ j e
        simp [htau] at h
        have ee : u j≠0 ∧ repeated (Tr (opp A) j) v := e
        norm_num [I,ee,h,hC,raw]
      · have ee : ¬(u j≠0 ∧ repeated (Tr (opp A) j) v) := e
        simpa [I,ee] using raw_nn (A tau j) 1 (c j)
    have hsecond : repeatCount (Tr (opp A)) u v≤∑ j,raw (A tau j) 2 (c j) := by
      unfold repeatCount
      apply sum_le_sum
      intro j _
      by_cases e : Jp j
      · have h := hval tau j e
        have hC := hJ j e
        simp [htau] at h
        have ee : u j≠0 ∧ repeated (Tr (opp A) j) v := e
        norm_num [I,ee,h,hC,raw]
      · have ee : ¬(u j≠0 ∧ repeated (Tr (opp A) j) v) := e
        simpa [I,ee] using raw_nn (A tau j) 2 (c j)
    have hw := (k_w _ (show 0≤zcount (A tau) by omega)).2.2.2.2 (by omega : 0<zcount (A tau))
    unfold defect
    omega
  have hsingle (i : ix n) (hi : r i≠0) : defect (A i) c≤G A r c := by
    unfold G
    have h := single_le_sum (s:=univ) (fun k _=>mul_nonneg (ind_bounds (r k≠0)).1 (defect_nonneg (A k) c)) (mem_univ i)
    simpa [I,hi] using h
  have hnotomit : r tau≠0 := by
    intro ho
    have hrow (i : ix n) (hi : i≠tau) :
        (∑ j,I (c j≠2 ∧ A i j≠1))≤2*(I (r i≠0)*defect (A i) c) := by
      have hr : r i≠0 := by
        intro e
        have := indicator_pair r 0 i tau e ho hi
        omega
      have hsecond : 2*repeatCount (Tr (opp A)) u v≤∑ j,raw (A i j) 2 (c j) := by
        unfold repeatCount
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        by_cases e : Jp j
        · have h := hval i j e
          have hC := hJ j e
          simp [huniq i hi] at h
          have ee : u j≠0 ∧ repeated (Tr (opp A) j) v := e
          norm_num [I,ee,h,hC,raw]
        · have ee : ¬(u j≠0 ∧ repeated (Tr (opp A) j) v) := e
          simpa [I,ee] using raw_nn (A i j) 2 (c j)
      have hsm := hsingle i hr
      have hh := outside_disagreement (A i) c (ha i) hc (by omega)
      simpa [I,hr] using hh
    have hcover (j : ix n) :
        I (c j≠2 ∧ A tau j=0)≤∑ i,I (i≠tau ∧ c j≠2 ∧ A i j≠1) := by
      by_cases e : c j≠2 ∧ A tau j=0
      · have hex : ∃ i,i≠tau ∧ A i j≠1 := by
          by_contra h
          push_neg at h
          have hsum : (∑ i,A i j)=(n:ℤ)-1 := by
            calc
              _ = ∑ i,(1-I (i=tau)) := by
                apply sum_congr rfl
                intro i _
                by_cases hi : i=tau
                · subst i
                  simp [I,e.2]
                · simp [I,hi,h i hi]
              _ = _ := by rw [sum_sub_distrib]; simp [I]
          have hh := hm.2 j
          omega
        obtain ⟨i,hi,hn1⟩ := hex
        have hh := single_le_sum (s:=univ) (fun k _=>(ind_bounds (k≠tau ∧ c j≠2 ∧ A k j≠1)).1) (mem_univ i)
        simpa [I,e,hi,hn1] using hh
      · simpa [I,e] using (sum_nonneg (s:=univ) (fun i _=>(ind_bounds (i≠tau ∧ c j≠2 ∧ A i j≠1)).1))
    have hcover' := sum_le_sum (s:=univ) (fun j (_ : j∈univ)=>hcover j)
    change D≤∑ j,∑ i,I (i≠tau ∧ c j≠2 ∧ A i j≠1) at hcover'
    rw [sum_comm] at hcover'
    have hrow' : (∑ i,∑ j,I (i≠tau ∧ c j≠2 ∧ A i j≠1))≤2*G A r c := by
      unfold G
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      by_cases hi : i=tau
      · subst i
        simp [I,ho]
      · calc
          _ = ∑ j,I (c j≠2 ∧ A i j≠1) := by
            apply sum_congr rfl
            intro j _
            simp [hi]
          _ ≤ _ := hrow i hi
    omega
  have hbase := hsingle tau hnotomit
  have hn17 : n=17 := by omega
  have htaunrep : ¬repeated (A tau) c := by
    intro e
    exact (hR tau ⟨hnotomit,e⟩) htau
  have hcount : (n:ℤ)-cnt r 0-repeatCount A r c+3≤G A r c := by
    have hh (i : ix n) : 1-I (r i=0)-I (r i≠0 ∧ repeated (A i) c)+3*I (i=tau)≤I (r i≠0)*defect (A i) c := by
      by_cases hi : i=tau
      · subst i
        simpa [I,hnotomit,htaunrep] using hgtau
      · by_cases hr : r i=0
        · simp [I,hi,hr]
        · by_cases hrp : repeated (A i) c
          · simpa [I,hi,hr,hrp] using defect_nonneg (A i) c
          · have hnn := defect_nonneg (A i) c
            have hne : defect (A i) c≠0 := fun e=>hrp ((defect_zero_iff (A i) c (ha i) hc).1 e)
            simp [I,hi,hr,hrp]
            omega
    have h := sum_le_sum (s:=univ) (fun i (_ : i∈univ)=>hh i)
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←mul_sum] at h
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    have hi : (∑ i,I (i=tau))=1 := by simp [I]
    rw [hi] at h
    exact h
  exact ⟨hn17,by omega,tau,htau,hnotomit,huniq,hgtau⟩

theorem canonical_small_dense (A : ix n → ix n → ℤ)
    (hn : n=14 ∨ n=17) (ha : Residues A) (hm : Margins A 0)
    (r c u v : ix n → ℤ)
    (h1 : WeakCert A r c) (h2 : WeakCert (Tr (opp A)) u v)
    (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2)
    (hf : 4≤cnt c 2)
    (hhit : hitCount A c v≤repeatCount (Tr (opp A)) u v-3*cnt v 2+1) :
    n=17 ∧ 15≤repeatCount A r c := by
  have h := canonical_small_data A hn ha hm r c u v h1 h2 hJ hR hf hhit
  exact ⟨h.1,h.2.1⟩

end MyersonSupportNested


namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge
theorem sum_two_exceptions (tau eta : ix 17) (hne : tau≠eta) (a b d : ℤ) :
    (∑ i : ix 17, (if i=tau then a else if i=eta then b else d))=a+b+15*d := by
  classical
  have e (i : ix 17) : (if i=tau then a else if i=eta then b else d)=
      I (i=tau)*a+I (i=eta)*b+(1-I (i=tau)-I (i=eta))*d := by
    by_cases h : i=tau
    · subst i
      simp [I,hne]
    · by_cases h' : i=eta
      · subst i
        simp [I,Ne.symm hne]
      · simp [I,h,h']
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul,
      sum_sub_distrib,sum_sub_distrib]
  simp [I] <;> ring

theorem canonical17_profile (A : ix 17 → ix 17 → ℤ)
    (ha : Residues A) (hm : Margins A 0) (hcan : Canonical A) :
    ∃ (c : ix 17 → ℤ) (J : Finset (ix 17)) (tau eta : ix 17),
      tau≠eta ∧ cnt c 2=4 ∧ J.card=3 ∧ (∀ j∈J,c j=2) ∧
      (∀ j,A tau j=I (j∈J)) ∧ (∀ j,A eta j=2*I (j∈J)) ∧
      (∀ i,i≠tau → i≠eta → ∀ j,A i j=word c j) := by
  classical
  obtain ⟨r,c,u,v,h1,h2,hJ,hR,hf,hF,hhit⟩ := hcan
  obtain ⟨_,h15,tau,htau,hact,huniq,hgtau⟩ :=
    canonical_small_data A (Or.inr rfl) ha hm r c u v h1 h2 hJ hR hf hhit
  have hc := h1.2.1
  have he := h1.2.2.1
  have hg := h1.2.2.2.2.2.1
  have hrep := h1.2.2.2.2.2.2.1
  have hle := repeatCount_le_size A r c
  have hfmod := h1.2.2.2.2.1
  have hf4 : cnt c 2=4 := by norm_num at hg hle; omega
  let J : Finset (ix 17) := univ.filter (fun j=>u j≠0 ∧ repeated (Tr (opp A) j) v)
  have hmem (j : ix 17) : j∈J ↔ u j≠0 ∧ repeated (Tr (opp A) j) v := by simp [J]
  have hjcard : repeatCount (Tr (opp A)) u v=(J.card:ℤ) := by
    rw [←MyersonSupportZeroBoost.sum_indicator J]
    unfold repeatCount
    apply sum_congr rfl
    intro j _
    simp [hmem]
  have hJC (j : ix 17) (hj : j∈J) : c j=2 := hJ j ((hmem j).1 hj)
  have hsub : (J.card:ℤ)≤cnt c 2 := by
    rw [←MyersonSupportZeroBoost.sum_indicator J]
    unfold cnt
    apply sum_le_sum
    intro j _
    by_cases e : j∈J
    · simp [I,e,hJC j e]
    · simp [I,e]
      exact (ind_bounds (c j=2)).1
  have hs := h2.2.2.2.1
  have hj := h2.2.2.2.2.2.2.1
  have hs1 : cnt v 2=1 := by omega
  have hG : G A r c≤4 := by norm_num at hg; omega
  have hGtau : defect (A tau) c≤G A r c := by
    unfold G
    have hh := single_le_sum (s:=univ) (fun k _=>mul_nonneg (ind_bounds (r k≠0)).1 (defect_nonneg (A k) c)) (mem_univ tau)
    simpa [I,hact] using hh
  have hg4 : defect (A tau) c=4 := by omega
  have hzeroDef (i : ix 17) (hi : i≠tau) (hr : r i≠0) : defect (A i) c=0 := by
    have hpair : defect (A tau) c+defect (A i) c≤G A r c := by
      have hh : (∑ k,(I (k=tau)*defect (A tau) c+I (k=i)*defect (A i) c))≤G A r c := by
        unfold G
        apply sum_le_sum
        intro k _
        by_cases e : k=tau
        · subst k
          simp [I,hact,Ne.symm hi]
        · by_cases d : k=i
          · subst k
            simp [I,hr,hi]
          · simp [I,e,d]
            split
            · omega
            · exact defect_nonneg (A k) c
      rw [sum_add_distrib,←sum_mul,←sum_mul] at hh
      simpa [I] using hh
    have hnn := defect_nonneg (A i) c
    omega
  have hrepeat (i : ix 17) (hi : i≠tau) (hr : r i≠0) : repeated (A i) c :=
    (defect_zero_iff (A i) c (ha i) hc).1 (hzeroDef i hi hr)
  have hTone (j : ix 17) (hj : j∈J) : A tau j=1 := by
    have h := ((hmem j).1 hj).2 tau
    change (-A tau j)%3=word v tau at h
    simp [word,htau] at h
    have e := ha tau j
    omega
  have hhitT : (∑ j,I (c j≠2 ∧ A tau j≠0))≤hitCount A c v := by
    unfold hitCount
    apply sum_le_sum
    intro j _
    by_cases e : c j≠2 ∧ A tau j≠0
    · have ee : c j≠2 ∧ ∃ i,v i=2 ∧ A i j≠0 := ⟨e.1,tau,htau,e.2⟩
      simp [I,e,ee]
    · simpa [I,e] using (ind_bounds (c j≠2 ∧ ∃ i,v i=2 ∧ A i j≠0)).1
  have hz : 11≤zcount (A tau) := by
    have hline (j : ix 17) : 1≤I (c j=2)+I (A tau j=0)+I (c j≠2 ∧ A tau j≠0) := by
      by_cases e : c j=2 <;> by_cases e' : A tau j=0 <;> simp [I,e,e']
    have hsum := sum_le_sum (s:=univ) (fun j (_:j∈univ)=>hline j)
    rw [sum_add_distrib,sum_add_distrib] at hsum
    change (∑ _j : ix 17,(1:ℤ))≤cnt c 2+zcount (A tau)+∑ j,I (c j≠2 ∧ A tau j≠0) at hsum
    have hconst : (∑ _j : ix 17,(1:ℤ))=17 := by norm_num
    rw [hconst] at hsum
    omega
  have hraw1 : (J.card:ℤ)≤∑ j,raw (A tau j) 1 (c j) := by
    rw [←MyersonSupportZeroBoost.sum_indicator J]
    apply sum_le_sum
    intro j _
    by_cases e : j∈J
    · norm_num [I,e,hTone j e,hJC j e,raw]
    · simpa [I,e] using raw_nn (A tau j) 1 (c j)
  have hraw2 (j : ix 17) : I (j∈J)≤raw (A tau j) 2 (c j) := by
    by_cases e : j∈J
    · norm_num [I,e,hTone j e,hJC j e,raw]
    · simpa [I,e] using raw_nn (A tau j) 2 (c j)
  have hraw2sum : (J.card:ℤ)≤∑ j,raw (A tau j) 2 (c j) := by
    rw [←MyersonSupportZeroBoost.sum_indicator J]
    exact sum_le_sum (fun j _=>hraw2 j)
  have hw := (k_w _ (show 0≤zcount (A tau) by omega)).2.2.2.1
  have hg' : (∑ j,raw (A tau j) 2 (c j))=3 := by
    unfold defect at hg4
    omega
  have hj3 : J.card=3 := by omega
  have hdiff : (∑ j,(raw (A tau j) 2 (c j)-I (j∈J)))=0 := by
    rw [sum_sub_distrib,hg',MyersonSupportZeroBoost.sum_indicator,hj3]
    norm_num
  have hrawExact (j : ix 17) : raw (A tau j) 2 (c j)=I (j∈J) := by
    have hh := single_le_sum (s:=univ) (fun k _=>sub_nonneg.mpr (hraw2 k)) (mem_univ j)
    rw [hdiff] at hh
    have he := hraw2 j
    omega
  have hCzero (j : ix 17) (hc : c j=2) (hj : j∉J) : A tau j=0 := by
    have h := hrawExact j
    have he := ha tau j
    have e : A tau j=0 ∨ A tau j=1 ∨ A tau j=2 := by omega
    rcases e with e|e|e
    · exact e
    · norm_num [I,hj,raw,hc,e] at h
    · norm_num [I,hj,raw,hc,e] at h
  let L (j : ix 17) := if c j=2 then 0 else A tau j
  have hL0 (j : ix 17) : 0≤L j := by have hh := ha tau j; unfold L; split <;> omega
  have hL2 (j : ix 17) : L j≤2*I (c j≠2 ∧ A tau j≠0) := by
    have h := ha tau j
    by_cases e : c j=2 <;> by_cases d : A tau j=0 <;> simp [L,I,e,d] <;> omega
  have hLsum : (∑ j,L j)≤2 := by
    have h := sum_le_sum (s:=univ) (fun j (_:j∈univ)=>hL2 j)
    rw [←mul_sum] at h
    omega
  have hTauSplit (j : ix 17) : A tau j=I (j∈J)+L j := by
    by_cases e : j∈J
    · simp [I,e,L,hJC j e,hTone j e]
    · by_cases d : c j=2
      · simp [I,e,L,d,hCzero j d e]
      · simp [I,e,L,d]
  have hTauTotal : (∑ j,A tau j)=3+∑ j,L j := by
    simp_rw [hTauSplit]
    rw [sum_add_distrib,MyersonSupportZeroBoost.sum_indicator,hj3]
    norm_num
  have hnn : 0≤∑ j,L j := sum_nonneg (fun j _=>hL0 j)
  have hmod := hm.1 tau
  have hLsum0 : (∑ j,L j)=0 := by omega
  have hT (j : ix 17) : A tau j=I (j∈J) := by
    have hh := single_le_sum (s:=univ) (fun k _=>hL0 k) (mem_univ j)
    rw [hLsum0] at hh
    have hn := hL0 j
    have he := hTauSplit j
    omega
  have hout : ∃ j,c j≠2 := by
    by_contra h
    push_neg at h
    have e : cnt c 2=17 := by simp [cnt,I,h]
    omega
  obtain ⟨j0,hj0⟩ := hout
  have hEta : ∃ i,r i=0 := by
    by_contra h
    push_neg at h
    have ht0 : A tau j0=0 := by
      have hnot : j0∉J := fun e=>hj0 (hJC j0 e)
      simp [hT,I,hnot]
    have hsum : (∑ i,A i j0)=16 := by
      calc
        _ = ∑ i,(1-I (i=tau)) := by
          apply sum_congr rfl
          intro i _
          by_cases e : i=tau
          · subst i
            simp [I,ht0]
          · have he := hrepeat i e (h i) j0
            simp [I,e,he,word,hj0]
        _ = _ := by rw [sum_sub_distrib]; norm_num [I]
    have hmod := hm.2 j0
    omega
  obtain ⟨eta,heta⟩ := hEta
  have hne : tau≠eta := by intro e; exact hact (e ▸ heta)
  have hRR (i : ix 17) (hi : i≠tau) (he : i≠eta) : ∀ j,A i j=word c j := by
    have hr : r i≠0 := by
      intro e
      have := indicator_pair r 0 i eta e heta he
      omega
    exact hrepeat i hi hr
  have hE (j : ix 17) : A eta j=2*I (j∈J) := by
    have hsum : (∑ i,A i j)=A tau j+A eta j+15*word c j := by
      calc
        _ = ∑ i,(if i=tau then A tau j else if i=eta then A eta j else word c j) := by
          apply sum_congr rfl
          intro i _
          by_cases e : i=tau
          · subst i
            simp
          · by_cases d : i=eta
            · subst i
              simp [e]
            · simp [e,d,hRR i e d j]
        _ = _ := sum_two_exceptions tau eta hne _ _ _
    rw [hT j] at hsum
    have hmod := hm.2 j
    have hh := ha eta j
    by_cases e : j∈J <;> simp [I,e] at hsum ⊢ <;> omega
  exact ⟨c,J,tau,eta,hne,hf4,hj3,hJC,hT,hE,hRR⟩

end MyersonSupportNested

namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportFixedFactor
-- Uniform scaled profile for the sole small canonical shape.  The marked
-- negative word is selected at weight 2/3, so no choice of two columns is needed.
theorem small_pattern_lift (A : ix 17 → ix 17 → ℤ) (c : ix 17 → ℤ)
    (J : Finset (ix 17)) (tau eta : ix 17) (hne : tau≠eta)
    (hC : cnt c 2=4) (hJ : J.card=3) (hJC : ∀ j∈J,c j=2)
    (ha : Residues A) (hm : Margins A 0)
    (hT : ∀ j,A tau j=I (j∈J))
    (hE : ∀ j,A eta j=2*I (j∈J))
    (hR : ∀ i,i≠tau → i≠eta → ∀ j,A i j=word c j) :
    Within A 23 := by
  classical
  let C (j : ix 17) := I (c j=2)
  let B (j : ix 17) := I (j∈J)
  let D (j : ix 17) := 33-15*C j-2*B j
  let F (i j : ix 17) := if i=tau then 45*B j else if i=eta then 30*B j else D j
  have hc : (∑ j,C j)=4 := hC
  have hj : (∑ j,B j)=3 := by
    rw [show (∑ j,B j)=(J.card:ℤ) from MyersonSupportZeroBoost.sum_indicator J,hJ]
    norm_num
  have hbt (j : ix 17) : 0≤B j ∧ B j≤1 := ind_bounds _
  have hct (j : ix 17) : 0≤C j ∧ C j≤1 := ind_bounds _
  have hbc (j : ix 17) : B j≤C j := by
    by_cases h : j∈J
    · simp [B,C,I,h,hJC j h]
    · simpa [B,I,h] using (hct j).1
  have hword (j : ix 17) : word c j=1+C j := by
    by_cases h : c j=2 <;> simp [word,C,I,h]
  have hmassR (j : ix 17) : mass (word c j)=2-C j := by
    by_cases h : c j=2 <;> norm_num [word,C,I,mass,h]
  have hmassT (j : ix 17) : mass (I (j∈J))=2*B j := by
    by_cases h : j∈J <;> norm_num [B,I,mass,h]
  have hmassE (j : ix 17) : mass (2*I (j∈J))=B j := by
    by_cases h : j∈J <;> norm_num [B,I,mass,h]
  have htwoR (j : ix 17) : two (word c j) (D j)=18*C j-2*B j := by
    by_cases h : c j=2
    · simp [word,two,D,C,I,h]
    · have h0 : j∉J := fun he=>h (hJC j he)
      simp [word,two,D,C,B,I,h,h0]
  have htwoT (j : ix 17) : two (I (j∈J)) (45*B j)=0 := by
    by_cases h : j∈J <;> norm_num [two,I,B,h]
  have htwoE (j : ix 17) : two (2*I (j∈J)) (30*B j)=30*B j := by
    by_cases h : j∈J <;> norm_num [two,I,B,h]
  have hf (i j : ix 17) : 0≤F i j ∧ F i j≤45 ∧ (A i j=0 → F i j=0) := by
    by_cases hi : i=tau
    · subst i
      rw [hT]
      by_cases h : j∈J <;> norm_num [F,B,I,h]
    · by_cases he : i=eta
      · subst i
        rw [hE]
        by_cases h : j∈J <;> norm_num [F,B,I,h,hi]
      · rw [hR i hi he]
        have h0 := hbt j
        have h1 := hct j
        simp [F,hi,he,D,hword]
        omega
  have hs (a b d : ℤ) :
      (∑ i : ix 17, (if i=tau then a else if i=eta then b else d))=a+b+15*d :=
    sum_two_exceptions tau eta hne a b d
  have htrow (i : ix 17) : target (A i) 13 10=
      (if i=tau then 3 else if i=eta then 2 else 11) := by
    have hm' : (∑ j,mass (A i j))+(13:ℤ)-10=3*target (A i) 13 10 :=
      (target_exact (A i) 13 10 (ha i) (by simpa using hm.1 i)).symm
    by_cases hi : i=tau
    · subst i
      simp_rw [hT,hmassT,←mul_sum] at hm'
      rw [hj] at hm'
      simp
      omega
    · by_cases he : i=eta
      · subst i
        simp_rw [hE,hmassE] at hm'
        rw [hj] at hm'
        simp [hi]
        omega
      · simp_rw [hR i hi he,hmassR] at hm'
        rw [sum_sub_distrib,hc] at hm'
        simp at hm'
        simp [hi,he]
        omega
  have hrow (i : ix 17) : (∑ j,F i j)=45*(target (A i) 13 10+0-0) ∧
      (∑ j,two (A i j) (F i j))≤45*((13:ℕ):ℤ)-45*target (A i) 13 10 := by
    rw [htrow]
    by_cases hi : i=tau
    · subst i
      simp only [F,if_pos rfl]
      simp_rw [hT,htwoT,←mul_sum]
      norm_num [hj]
    · by_cases he : i=eta
      · subst i
        have hfe (j : ix 17) : F eta j=30*B j := by simp [F,hi]
        have hte (j : ix 17) : two (A eta j) (F eta j)=30*B j := by rw [hE,hfe,htwoE]
        simp_rw [hte,hfe,←mul_sum]
        norm_num [hi,hj]
      · simp only [F,if_neg hi,if_neg he]
        simp_rw [hR i hi he,htwoR,D,sum_sub_distrib,←mul_sum]
        norm_num [hc,hj]
  have htcol (j : ix 17) : target (fun i=>A i j) 13 10=11-5*C j+B j := by
    have hm' := target_exact (fun i=>A i j) 13 10 (fun i=>ha i j) (by simpa using hm.2 j)
    have e (i : ix 17) : mass (A i j)=
        if i=tau then 2*B j else if i=eta then B j else 2-C j := by
      by_cases hi : i=tau
      · subst i
        simp [hT,hmassT]
      · by_cases he : i=eta
        · subst i
          simp [hi,hE,hmassE]
        · simp [hi,he,hR i hi he,hmassR]
    simp_rw [e,hs] at hm'
    norm_num at hm'
    omega
  have hcol (j : ix 17) : (∑ i,F i j)=45*(target (fun i=>A i j) 13 10+0-0) ∧
      (∑ i,two (A i j) (F i j))≤45*((13:ℕ):ℤ)-45*target (fun i=>A i j) 13 10 := by
    have e (i : ix 17) : two (A i j) (F i j)=
        if i=tau then 0 else if i=eta then 30*B j else 18*C j-2*B j := by
      by_cases hi : i=tau
      · subst i
        simp [F,hT,htwoT]
      · by_cases he : i=eta
        · subst i
          simp [F,hi,hE,htwoE]
        · simp [F,hi,he,hR i hi he,htwoR]
    rw [htcol]
    simp_rw [e,hs]
    change (∑ i, if i=tau then 45*B j else if i=eta then 30*B j else D j)=_ ∧ _
    rw [hs]
    have h0 := hbt j
    have h1 := hct j
    have h2 := hbc j
    unfold D
    omega
  refine ⟨13,10,by decide,?_⟩
  apply fixed_profile_scaled_to_signed A F 45 (by norm_num) 13 10
    (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) ha
    (fun i=>by simpa using hm.1 i) (fun j=>by simpa using hm.2 j)
  · intro i; norm_num
  · simp
  · simp
  · exact hf
  · intro i
    have hh := hrow i
    constructor
    · exact hh.1
    · norm_num at hh ⊢
      linarith [hh.2]
  · intro j
    have hh := hcol j
    constructor
    · exact hh.1
    · norm_num at hh ⊢
      linarith [hh.2]

theorem canonical17_lift (A : ix 17 → ix 17 → ℤ)
    (ha : Residues A) (hm : Margins A 0) (hcan : Canonical A) : Within A 23 := by
  obtain ⟨c,J,tau,eta,hne,hC,hJ,hJC,hT,hE,hR⟩ := canonical17_profile A ha hm hcan
  exact small_pattern_lift A c J tau eta hne hC hJ hJC ha hm hT hE hR

end MyersonSupportNested

namespace MyersonSupportClassB
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly

-- The exact original worst-case minimum distinct nonzero field support.
-- Upper for every semimagic matrix, lower attained by an actual matrix.
@[expose] public def Sharp (m : ℕ) : Prop :=
  (∀ A : ix (3*m+2) → ix (3*m+2) → ZMod 3, MyersonSupport.SemiMagicF3 A →
    ∃ S : Finset (Equiv.Perm (ix (3*m+2))), ∃ c : Equiv.Perm (ix (3*m+2)) → ZMod 3,
      S.card ≤ 4*m+3 ∧ (∀ σ∈S,c σ≠0) ∧
      ∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0)) ∧
  (∃ A : ix (3*m+2) → ix (3*m+2) → ZMod 3, MyersonSupport.SemiMagicF3 A ∧
    ∀ (S : Finset (Equiv.Perm (ix (3*m+2)))) (c : Equiv.Perm (ix (3*m+2)) → ZMod 3),
      (∀ σ∈S,c σ≠0) →
      (∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0)) →
      4*m+3≤S.card)

public theorem sharp_from_nested (m : ℕ) (hm : 2≤m)
    (hnested : ∀ A : ix (3*m+2) → ix (3*m+2) → ℤ,
      Residues A → Margins A 0 → Canonical A → Within A (4*m+3)) : Sharp m := by
  constructor
  · exact MyersonSupportShiftOne.field_upper_from_two_constructions m hm
      (fun A ha hM hz => MyersonSupportZeroBoost.zero_line_construction A m (by push_cast; ring)
        (by omega) ha hM hz) hnested
  · obtain ⟨A,ha,hL⟩ := MyersonSupportWorkerB.field_lower (3*m+2) (by omega)
    refine ⟨A,ha,?_⟩
    intro S c hc hrep
    have h := hL S c hc hrep
    omega

public theorem sharp_small (m : ℕ) (hm : 2≤m) (hsmall : m≤3) : Sharp m := by
  apply sharp_from_nested m hm
  intro A ha hM hCan
  have h := MyersonSupportShiftOne.canonical_size A hCan
  omega

public theorem sharp_m4 : Sharp 4 := by
  apply sharp_from_nested 4 (by decide)
  intro A ha hm hcan
  obtain ⟨r,c,u,v,h1,h2,hJ,hR,hf,hF,hhit⟩ := hcan
  have h := MyersonSupportNested.canonical_small_dense A (Or.inl rfl) ha hm r c u v h1 h2 hJ hR hf hhit
  omega

public theorem sharp_m5 : Sharp 5 := by
  apply sharp_from_nested 5 (by decide)
  exact MyersonSupportNested.canonical17_lift

end MyersonSupportClassB
#print axioms MyersonSupportConcreteReserve.good_of_margins
#print axioms MyersonSupportConcreteReserve.network_or_bad_cut
#print axioms MyersonSupportConcreteReserve.network_to_signed
#print axioms MyersonSupportConcreteReserve.bad_cut_to_weak
#print axioms MyersonSupportConcreteReserve.signed_or_weak
#print axioms MyersonSupportConcreteReserve.signed_or_nested
#print axioms MyersonSupportBlockFactor.round_blocks
#print axioms MyersonSupportBlockFactor.three_boost
#print axioms MyersonSupportZeroBoost.zero_line_construction
#print axioms MyersonSupportShiftOne.field_upper_from_two_constructions
#print axioms MyersonSupportWorkerB.field_lower
#print axioms MyersonSupportClassB.sharp_from_nested
#print axioms MyersonSupportClassB.sharp_small
#print axioms MyersonSupportClassB.sharp_m4
#print axioms MyersonSupportNested.canonical17_profile
#print axioms MyersonSupportNested.small_pattern_lift
#print axioms MyersonSupportNested.canonical17_lift
#print axioms MyersonSupportClassB.sharp_m5
