module
public import BackwardF1FinishCuts
public import BackwardF1Frontier
namespace MyersonSupportBackwardWeights
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportSurplusAdmission MyersonSupportGlobalFrontier MyersonSupportZeroCGeometry
variable {n : ℕ}

-- All small and large failures are handled on the original input.
theorem actual_f1_with_protection (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf1 : cnt c 2=1)
    (hz:¬ZeroC A r c) (hs:NoSurplus A r c) (j0:ix n) (hC:Cset c={j0})
    (K:Finset (ix n)) (hK:K.card≤1) (hKO:K⊆Oset c)
    (hKz:∀ j∈K,2≤cz A j)
    (hp:∀ i∈(univ:Finset (ix n))\MyersonSupportNested.ordRows A r c,(∑ j,A i j)=1→K.Nonempty) :
    Within A (4*m) := by
  classical
  by_cases hsp:OneSpecial A (MyersonSupportNested.ordRows A r c) j0
  · rcases actual_or_cut A r c m hn hm4 ha hm hw hb hz hs K hK hKO false with h|⟨x,y,t,d,l,L,U,V,W,Z,φ,J,T,u,b,H,D⟩
    · exact h
    · exact False.elim (f1_special_free A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K x y t d l L U V W Z φ J T u b H D hsp)
  · rcases actual_or_cut A r c m hn hm4 ha hm hw hb hz hs K hK hKO true with h|⟨x,y,t,d,l,L,U,V,W,Z,φ,J,T,u,b,H,D⟩
    · exact h
    · exact f1_finish_true A r c m hn hm4 ha hm hw hb hf1 hz j0 hC K hK hKO hKz hp x y t d l L U V W Z φ J T u b H D hsp

theorem actual_f1 (A : ix n→ix n→ℤ) (r c : ix n→ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)) (hm4 : 4≤m) (ha : Residues A) (hm : Margins A 1)
    (hw : WeakA A r c) (hb : Backward A r c) (hf1 : cnt c 2=1)
    (hmax : repeatCount A r c≤(n:ℤ)-4) (hz:¬ZeroC A r c) (hs:NoSurplus A r c) :
    Within A (4*m) := by
  classical
  let R := MyersonSupportNested.ordRows A r c
  let M := (univ:Finset (ix n))\R
  have hc : ((Cset c).card:ℤ)=1 := by rw [cardC c,hf1]
  obtain ⟨j0,hC⟩ := card_eq_one.mp (show (Cset c).card=1 by omega)
  by_cases h:∃ j∈Oset c,2≤cz A j
  · obtain ⟨j,hj,hzj⟩ := h
    exact actual_f1_with_protection A r c m hn hm4 ha hm hw hb hf1 hz hs j0 hC {j}
      (by simp) (by simpa using hj) (by
        intro k hk
        have he : k = j := by simpa using hk
        subst k
        exact hzj) (by simp)
  · have hall : ∀ j∈Oset c,cz A j≤1 := fun j hj=>by by_contra! h'; exact h ⟨j,hj,by omega⟩
    by_cases he:∃ i∈M,(∑ j,A i j)=1
    · obtain ⟨i,hi,hsum⟩ := he
      exact MyersonSupportExceptionalUniversal.backward_singleton_lowzeros A r c m hn (by omega) ha hm hw hb (by omega) i (mem_sdiff.mp hi).2 hsum hall
    · exact actual_f1_with_protection A r c m hn hm4 ha hm hw hb hf1 hz hs j0 hC ∅
        (by simp) (by simp) (by simp) (fun i hi hsum=>False.elim (he ⟨i,hi,hsum⟩))

end MyersonSupportBackwardWeights

namespace MyersonSupportFewMarks
open MyersonSupportBAssembly MyersonSupportAReserve MyersonSupportReserveCut MyersonSupportGlobalFrontier MyersonSupportSmallDirectional MyersonSupportModOne

-- No residual hypothesis: the entire actual last branch is solved.
theorem backward_one_complete : BackwardOne := by
  intro m hm A r c ha hM hw hb hf hmax hz hs
  have hn : ((3*m:ℕ):ℤ)=3*(m:ℤ) := by push_cast; ring
  exact MyersonSupportBackwardWeights.actual_f1 A r c m hn hm ha hM hw hb hf hmax hz hs

public theorem global_sharp :
    ∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3) :=
  global_sharp_iff_one.mpr backward_one_complete

end MyersonSupportFewMarks
#print axioms MyersonSupportBackwardWeights.actual_f1
#print axioms MyersonSupportFewMarks.backward_one_complete
#print axioms MyersonSupportFewMarks.global_sharp
