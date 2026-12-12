module
public import GlobalSurplus
namespace MyersonSupportSmallDirectional
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportConcreteReserve MyersonSupportBAssembly MyersonSupportAReserve
variable {n : ℕ}

-- The former n>=12 restriction is redundant: the rectangle lower bound
-- already contradicts a,p>=2 because (a-2)*(p-1)>=0.
theorem classifier (n a b c p q r S : ℤ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hp : 0≤p) (hq : 0≤q) (hr : 0≤r)
    (hrow : a+b+c=n) (hcol : p+q+r=n)
    (hrect : a*p+b*q-p≤S) (hzero : a=0 → b*q≤S)
    (hmod : (S+c+r-a-p)%3=0) (hneg : S+c+r-a-p<0) :
    (a≤1 ∧ q=0) ∨ (p≤1 ∧ b=0) := by
  have hstrict : S+c+r-a-p≤ -3 := by omega
  by_cases ha2 : 2≤a
  · by_cases hp2 : 2≤p
    · exfalso
      have hh := mul_nonneg (show 0≤a-2 by omega) (show 0≤p-1 by omega)
      have hbq := mul_nonneg hb hq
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

theorem negative_cut_small_all (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℤ)
    (hn : (n:ℤ)=3*m)
    (hA : ∀ i j, 0≤A i j ∧ A i j≤2)
    (hr : ∀ i, 0≤r i ∧ r i≤2) (hc : ∀ j, 0≤c j ∧ c j≤2)
    (hR : ∀ i, (∑ j, A i j)%3=1) (hC : ∀ j, (∑ i, A i j)%3=1)
    (hRn : ∀ i, ∃ j, A i j≠0) (hCn : ∀ j, ∃ i, A i j≠0)
    (hneg : (∑ i, capRA m (A i) (r i))+(∑ j, capCA m (fun i => A i j) (c j))+
       (∑ i, ∑ j, cross (A i j) (r i) (c j))<(∑ i, tA (A i))) :
    (cnt r 0≤1 ∧ cnt c 1=0) ∨ (cnt c 0≤1 ∧ cnt r 1=0) := by
  have h := actual_cut_identityA A r c m hn hA hr hc hR hC hRn hCn
  have hh := rectangle_charge A r c hA hr hc
  apply classifier (n:ℤ) (cnt r 0) (cnt r 1) (cnt r 2) (cnt c 0) (cnt c 1) (cnt c 2) (score A r c)
    (cnt_nn r 0) (cnt_nn r 1) (cnt_nn r 2) (cnt_nn c 0) (cnt_nn c 1) (cnt_nn c 2)
    (cnt_sum r hr) (cnt_sum c hc) hh.1 hh.2
  · omega
  · omega


theorem weak_of_cut_all (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ))
    (ha : Residues A) (hm : Margins A 1)
    (hr : ∀ i,0≤r i ∧ r i≤2) (hc : ∀ j,0≤c j ∧ c j≤2)
    (hRn : ∀ i,∃ j,A i j≠0) (hCn : ∀ j,∃ i,A i j≠0)
    (hneg : (∑ i,capRA m (A i) (r i))+(∑ j,capCA m (fun i=>A i j) (c j))+
      (∑ i,∑ j,cross (A i j) (r i) (c j)) < ∑ i,tA (A i)) :
    WeakA A r c ∨ WeakA (trans A) c r := by
  have hh := negative_cut_small_all A r c m hn ha hr hc hm.1 hm.2 hRn hCn hneg
  have hid := actual_cut_identityA A r c m hn ha hr hc hm.1 hm.2 hRn hCn
  rcases hh with ⟨he,hq⟩|⟨he,hq⟩
  · left
    have hcs (j : ix n) : c j=0 ∨ c j=2 := by have hh:=hc j; have :=cnt_zero c 1 hq j; omega
    exact weak_of_oriented A r c m hn ha hm hr hcs he (Or.inl (by unfold Forward; omega))
  · right
    have hrs (i : ix n) : r i=0 ∨ r i=2 := by have hh:=hr i; have :=cnt_zero r 1 hq i; omega
    have hB : Backward (trans A) c r := by
      unfold Backward
      change score A r c+cnt c 2+cnt r 2-cnt c 0-cnt r 0≤ -3
      omega
    exact weak_of_oriented (trans A) c r m hn (fun i j=>ha j i) ⟨hm.2,hm.1⟩ hc hrs he (Or.inr hB)

theorem weak_of_graph_all (A : ix n → ix n → ℤ) (m : ℕ)
    (r r2 c c2 : ix n → Bool) (hn : (n:ℤ)=3*(m:ℤ))
    (ha : Residues A) (hm : Margins A 1)
    (hRn : ∀ i,∃ j,A i j≠0) (hCn : ∀ j,∃ i,A i j≠0)
    (hneg : graphCutA A m r r2 c c2 < MyersonSupportAReserve.D A) :
    WeakA A (fun i=>rowStatus (r i) (r2 i)) (fun j=>colStatus (c j) (c2 j)) ∨
    WeakA (trans A) (fun j=>colStatus (c j) (c2 j)) (fun i=>rowStatus (r i) (r2 i)) := by
  have hh := graph_cut_normalizationA A m r r2 c c2
  exact weak_of_cut_all A _ _ m hn ha hm
    (fun i=>rowStatus_range (r i) (r2 i)) (fun j=>colStatus_range (c j) (c2 j))
    hRn hCn (by unfold MyersonSupportAReserve.D at hneg; omega)

public theorem signed_or_directional_all (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ))
    (hmpos : 1≤m) (ha : Residues A) (hm : Margins A 1) :
    Within A (4*m) ∨ (∃ r c,WeakA A r c) ∨ (∃ r c,WeakA (trans A) r c) := by
  classical
  have hm1 : 1≤m := hmpos
  have hRn (i : ix n) : ∃ j,A i j≠0 := by
    by_contra! h
    have hh := hm.1 i
    simp [h] at hh
  have hCn (j : ix n) : ∃ i,A i j≠0 := by
    by_contra! h
    have hh := hm.2 j
    simp [h] at hh
  have hg := good_of_margins A m hn ha hm.1 hm.2 hRn hCn
  rcases network_or_bad_cut A m hg with ⟨x,hx⟩|⟨S,hb⟩
  · left
    exact ⟨2*m-1,2*m+1,by omega,network_to_signed A m hm1 hg hm.1 hm.2 x hx⟩
  · right
    have hd := MyersonSupportAReserve.delta_sum A m S
    by_cases hs : source∈S
    · by_cases ht : sink∈S
      · have hh := MyersonSupportAReserve.cut_both_inside A m S ha hs ht
        have hneg : graphCutA A m (outside S 0) (outside S 1) (outside S 3) (outside S 2)<MyersonSupportAReserve.D A := by omega
        rcases weak_of_graph_all A m _ _ _ _ hn ha hm hRn hCn hneg with h|h
        · exact Or.inl ⟨_,_,h⟩
        · exact Or.inr ⟨_,_,h⟩
      · have hh := mixed_cut_nonneg A m hg S (Or.inl ⟨hs,ht⟩)
        omega
    · by_cases ht : sink∈S
      · have hh := mixed_cut_nonneg A m hg S (Or.inr ⟨hs,ht⟩)
        omega
      · have hh := MyersonSupportAReserve.cut_both_outside A m S ha hs ht
        have hneg : graphCutA (trans A) m (inside S 3) (inside S 2) (inside S 0) (inside S 1)<MyersonSupportAReserve.D (trans A) := by omega
        rcases weak_of_graph_all (trans A) m _ _ _ _ hn (fun i j=>ha j i) ⟨hm.2,hm.1⟩ hCn hRn hneg with h|h
        · exact Or.inr ⟨_,_,h⟩
        · exact Or.inl ⟨_,_,h⟩


end MyersonSupportSmallDirectional

namespace MyersonSupportSmallDirectional
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportConcreteReserve MyersonSupportUniformCompletion
variable {n : ℕ}
theorem one_mark_all (A : ix n → ix n → ℤ) (c : ix n → ℤ) (i0 : ix n) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm2 : 2≤m)
    (ha : Residues A) (hm : Margins A 1)
    (hf : 1≤cnt c 2) (hfmod : cnt c 2%3=1)
    (hh : 2*cnt c 2+1≤(n:ℤ)-1)
    (hrep : ∀ i,i≠i0 → A i=word c) :
    Within A (4*m) := by
  classical
  let R : Finset (ix n) := univ.erase i0
  let C : Finset (ix n) := univ.filter (fun j=>c j=2)
  let O : Finset (ix n) := univ.filter (fun j=>c j≠2)
  let h : ℤ := n-1
  let f : ℤ := cnt c 2
  let l : ℤ := (f-1)/3
  let P : ℕ := 2*m+2
  let Q : ℕ := 2*m-2
  have hR : (R.card:ℤ)=h := by
    dsimp [R,h]
    rw [card_erase_of_mem (mem_univ i0),card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1≤n)]
    norm_num
  have hC : (C.card:ℤ)=f := by
    rw [←MyersonSupportZeroBoost.sum_indicator C]
    unfold C f cnt
    apply sum_congr rfl
    intro j _
    simp
  have hO : (O.card:ℤ)=(n:ℤ)-f := by
    rw [←MyersonSupportZeroBoost.sum_indicator O]
    have he : ∀ j : ix n,I (j∈O)=1-I (c j=2) := by
      intro j
      by_cases hj : c j=2 <;> simp [O,I,hj]
    simp_rw [he,sum_sub_distrib]
    simp [f,cnt]
  have hRi (i : ix n) : i∈R ↔ i≠i0 := by simp [R]
  have hword (j : ix n) : word c j=1 ∨ word c j=2 := by unfold word; split <;> omega
  have hcolsum (j : ix n) : (∑ i,A i j)=h*word c j+A i0 j := by
    rw [←sum_erase_add _ _ (mem_univ i0)]
    have he : (∑ i∈R,A i j)=∑ i∈R,word c j :=
      sum_congr rfl (fun i hi=>congrFun (hrep i ((hRi i).1 hi)) j)
    change (∑ i∈R,A i j)+A i0 j=_
    rw [he,sum_const,nsmul_eq_mul,hR]
  have hmark (j : ix n) : A i0 j=if c j=2 then 0 else 2 := by
    have hc := hm.2 j
    rw [hcolsum] at hc
    have hr := ha i0 j
    have hh' : h=3*(m:ℤ)-1 := by dsimp [h]; omega
    by_cases hj : c j=2 <;> simp [word,hj,hh'] at hc ⊢ <;> omega
  have hmassmark : (∑ j,mass (A i0 j))=(n:ℤ)-f := by
    rw [←hO,←MyersonSupportZeroBoost.sum_indicator O]
    apply sum_congr rfl
    intro j _
    by_cases hj : c j=2 <;> simp [hmark,hj,mass,I,O]
  have hmassword : (∑ j,mass (word c j))=2*(n:ℤ)-f := by
    have he : ∀ j : ix n,mass (word c j)=2-I (c j=2) := by
      intro j
      by_cases hj : c j=2 <;> norm_num [mass,word,I,hj]
    simp_rw [he,sum_sub_distrib]
    simp [f,cnt,mul_comm]
  have hmasscol (j : ix n) : (∑ i,mass (A i j))=if c j=2 then h else 2*h+1 := by
    rw [←sum_erase_add _ _ (mem_univ i0)]
    have he : (∑ i∈R,mass (A i j))=∑ i∈R,mass (word c j) :=
      sum_congr rfl (fun i hi=>by rw [hrep i ((hRi i).1 hi)])
    change (∑ i∈R,mass (A i j))+mass (A i0 j)=_
    rw [he,sum_const,nsmul_eq_mul,hR]
    by_cases hj : c j=2 <;> norm_num [hmark,hj,word,mass] <;> ring
  have hPQ : (P:ℤ)-(Q:ℤ)=4 := by
    dsimp [P,Q]
    rw [Nat.cast_sub (by omega : 2≤2*m)]
    push_cast
    ring
  have hmod : ((P:ℤ)-(Q:ℤ))%3=1 := by omega
  have hT : target (A i0) P Q=(m:ℤ)+1-l := by
    have ht := target_exact (A i0) P Q (ha i0) ((hm.1 i0).trans hmod.symm)
    rw [hmassmark,add_sub_assoc,hPQ] at ht
    dsimp [l,f] at *
    omega
  have hW : target (word c) P Q=2*(m:ℤ)+1-l := by
    unfold target
    rw [hmassword,add_sub_assoc,hPQ]
    dsimp [l,f]
    omega
  have htc (j : ix n) : target (fun i=>A i j) P Q=if c j=2 then (m:ℤ)+1 else 2*(m:ℤ)+1 := by
    unfold target
    rw [hmasscol,add_sub_assoc,hPQ]
    dsimp [h]
    by_cases hj : c j=2 <;> simp [hj] <;> omega
  have hpos : 0≤(m:ℤ)+1-l ∧ (m:ℤ)+1-l≤(O.card:ℤ) := by
    dsimp [h,f,l] at *
    omega
  obtain ⟨S,hS,hS_card⟩ := exists_subset_card_eq (show ((m:ℤ)+1-l).toNat≤O.card by omega)
  let B (i j : ix n) : ℤ := I (i=i0 ∧ j∈S)
  let d (j : ix n) : ℤ := if c j=2 then (m:ℤ)+1 else 2*(m:ℤ)+1-I (j∈S)
  have hS0 (j : ix n) (hj : j∈S) : c j≠2 := by
    have he := hS hj
    simpa [O] using he
  have hBsum (j : ix n) : (∑ i,B i j)=I (j∈S) := by
    by_cases hj : j∈S <;> simp [B,I,hj]
  have hBtwo (i j : ix n) : two (A i j) (B i j)=B i j := by
    by_cases hi : i=i0 <;> by_cases hj : j∈S
    · subst i
      simp [two,B,I,hj,hmark,hS0 j hj]
    · simp [two,B,I,hj]
    · simp [two,B,I,hi]
    · simp [two,B,I,hi]
  have hCsum : (∑ j,two (word c j) (d j))=f*((m:ℤ)+1) := by
    rw [←hC,←MyersonSupportZeroBoost.sum_indicator C,mul_comm,mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hj : c j=2 <;> simp [two,word,d,C,I,hj]
  have hblock : f*((m:ℤ)+1)≤h*((P:ℤ)-target (word c) P Q) := by
    rw [hW]
    have he : f=3*l+1 := by dsimp [f,l]; omega
    have hl : 0≤l := by dsimp [l,f]; omega
    have hm' : 2*l+1≤(m:ℤ) := by dsimp [h,f,l] at *; omega
    have hh' : h=3*(m:ℤ)-1 := by dsimp [h]; omega
    dsimp [P]
    push_cast
    rw [he,hh']
    nlinarith
  refine ⟨P,Q,by dsimp [P,Q]; omega,?_⟩
  apply complete_scaled A B R (word c) P Q 1 (by omega) (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) d ha hm hmod
    (by omega) hword (fun i hi=>hrep i ((hRi i).1 hi)) (by simp) (by simp) (by simp)
  · intro i hi
    have hi0 := (hRi i).1 hi
    simp [B,I,hi0]
  · intro i j
    have hb := ind_bounds (i=i0 ∧ j∈S)
    refine ⟨hb.1,hb.2,?_⟩
    intro hz
    by_cases hi : i=i0 <;> by_cases hj : j∈S
    · subst i
      have hh := hmark j
      simp [hS0 j hj,hz] at hh
    · simp [B,I,hj]
    · simp [B,I,hi]
    · simp [B,I,hi]
  · intro i hi
    have hi0 : i=i0 := by by_contra he; exact hi ((hRi i).2 he)
    subst i
    have hs : (∑ j,B i0 j)=(m:ℤ)+1-l := by
      simp only [B,true_and]
      rw [MyersonSupportZeroBoost.sum_indicator S,hS_card]
      omega
    simp_rw [hBtwo]
    rw [hs,hT]
    dsimp [P]
    push_cast
    have hl : 0≤l := by dsimp [l,f]; omega
    omega
  · intro j
    rw [hR]
    have hh' : h=3*(m:ℤ)-1 := by dsimp [h]; omega
    have hb := ind_bounds (j∈S)
    unfold d
    split <;> omega
  · intro j
    simp_rw [hBtwo]
    rw [hBsum,htc]
    by_cases hj : c j=2
    · have hnot : j∉S := fun e=>hS0 j e hj
      simp [d,word,two,hj,I,hnot,P]
      omega
    · have hb := ind_bounds (j∈S)
      simp [d,word,two,hj,P]
      push_cast
      omega
  · rw [hCsum,hR]
    simpa using hblock

public theorem actual_one_mark_all (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm2 : 2≤m)
    (ha : Residues A) (hm : Margins A 1) (hw : MyersonSupportAReserve.WeakA A r c)
    (hcount : repeatCount A r c=(n:ℤ)-1) : Within A (4*m) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  have hR : (R.card:ℤ)=(n:ℤ)-1 := (MyersonSupportNested.ordRows_card A r c).trans hcount
  have hc : (univ \ R : Finset (ix n)).card=1 := by
    rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin]
    omega
  obtain ⟨i0,hi0⟩ := card_eq_one.mp hc
  apply one_mark_all A c i0 m hn hm2 ha hm hw.2.2.2.1 hw.2.2.2.2.1 (by rw [←hcount]; exact hw.2.2.2.2.2.2.1)
  intro i hi
  have hmem : i∈R := by
    by_contra hno
    have h := mem_sdiff.mpr ⟨mem_univ i,hno⟩
    change i∈univ \ R at h
    rw [hi0] at h
    exact hi (mem_singleton.mp h)
  funext j
  exact ((MyersonSupportNested.ordRows_mem A r c i).1 hmem).2 j

end MyersonSupportSmallDirectional
#print axioms MyersonSupportSmallDirectional.classifier
#print axioms MyersonSupportSmallDirectional.signed_or_directional_all
#print axioms MyersonSupportSmallDirectional.one_mark_all
#print axioms MyersonSupportSmallDirectional.actual_one_mark_all
