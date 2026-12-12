module
public import AReserve

namespace MyersonSupportUniformCompletion
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportFixedFactor MyersonSupportConcreteReserve
variable {n : ℕ}

-- All analytic repeated-row constructions can use one theorem, both
-- signs, arbitrary positive common denominator, balanced integer U,V.
theorem complete_scaled_profile (A B : ix n → ix n → ℤ) (R : Finset (ix n))
    (v : ix n → ℤ) (P Q : ℕ) (s : ℤ) (hs : 0<s)
    (ur uc vr vc d : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hR : 0<R.card) (hword : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hzero : ∀ i∈R,ur i=0 ∧ vr i=0 ∧ ∀ j,B i j=0)
    (hb : ∀ i j,0≤B i j ∧ B i j≤s ∧ (A i j=0 → B i j=0))
    (hmarked : ∀ i,i∉R →
      (∑ j,B i j)=s*(target (A i) P Q+vr i-ur i) ∧
      (∑ j,two (A i j) (B i j))≤s*((P:ℤ)-target (A i) P Q-2*ur i-vr i))
    (hd : ∀ j,0≤d j ∧ d j≤s*(R.card:ℤ))
    (hc : ∀ j,(∑ i,B i j)+d j=s*(target (fun i=>A i j) P Q+vc j-uc j) ∧
      (∑ i,two (A i j) (B i j))+two (v j) (d j)≤
       s*((P:ℤ)-target (fun i=>A i j) P Q-2*uc j-vc j))
    (htwo : (∑ j,two (v j) (d j))≤s*(R.card:ℤ)*((P:ℤ)-target v P Q)) :
    ∃ X, Profile A X ur uc vr vc P Q := by
  classical
  let h : ℤ := R.card
  have hp : 0<h := by dsimp [h]; exact_mod_cast hR
  have htr (i : ix n) := target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
  have htc (j : ix n) := target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
  have heq : (∑ i,target (A i) P Q)=∑ j,target (fun i=>A i j) P Q := by
    have hr := sum_congr (s₁:=univ) rfl (fun i _=>htr i)
    have hc' := sum_congr (s₁:=univ) rfl (fun j _=>htc j)
    rw [←mul_sum,sum_sub_distrib,sum_add_distrib] at hr hc'
    have hsum : (∑ i,∑ j,mass (A i j))=(∑ j,∑ i,mass (A i j)) := sum_comm
    omega
  have hrowB (i : ix n) :
      (∑ j,B i j)+I (i∈R)*(s*target v P Q)=s*(target (A i) P Q+vr i-ur i) := by
    by_cases hi : i∈R
    · obtain ⟨hu0,hv0,hb0⟩ := hzero i hi
      simp [hb0,I,hi,hrep i hi,hu0,hv0]
    · simpa [I,hi] using (hmarked i hi).1
  have hsumRow := sum_congr (s₁:=univ) rfl (fun i _=>hrowB i)
  have hsumCol := sum_congr (s₁:=univ) rfl (fun j _=>(hc j).1)
  rw [sum_add_distrib,←sum_mul,MyersonSupportZeroBoost.sum_indicator,←mul_sum,sum_sub_distrib,sum_add_distrib] at hsumRow
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_add_distrib] at hsumCol
  have hswap : (∑ i,∑ j,B i j)=(∑ j,∑ i,B i j) := sum_comm
  have hdtotal : (∑ j,d j)=s*h*target v P Q := by
    rw [heq,hv,hu,hswap] at hsumRow
    dsimp [h]
    nlinarith
  let F (i j : ix n) := h*B i j+I (i∈R)*d j
  have hfr (i : ix n) (hi : i∈R) (j : ix n) : F i j=d j := by
    simp [F,(hzero i hi).2.2 j,I,hi]
  have hfm (i : ix n) (hi : i∉R) (j : ix n) : F i j=h*B i j := by simp [F,I,hi]
  have hcell (i j : ix n) : 0≤F i j ∧ F i j≤s*h ∧ (A i j=0 → F i j=0) := by
    by_cases hi : i∈R
    · rw [hfr i hi j]
      refine ⟨(hd j).1,(hd j).2,?_⟩
      rw [hrep i hi]
      rcases hword j with e|e <;> simp [e]
    · rw [hfm i hi j]
      exact ⟨mul_nonneg hp.le (hb i j).1,
        by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hb i j).2.1 hp.le,
        fun e=>by rw [(hb i j).2.2 e,mul_zero]⟩
  have htwomul (a x : ℤ) : two a (h*x)=h*two a x := by
    unfold two
    split <;> simp
  have htwor (i j : ix n) :
      two (A i j) (F i j)=h*two (A i j) (B i j)+I (i∈R)*two (v j) (d j) := by
    by_cases hi : i∈R
    · rw [hfr i hi j,(hzero i hi).2.2 j,hrep i hi]
      simp [two,I,hi]
    · rw [hfm i hi,htwomul]
      simp [I,hi]
  have hrows (i : ix n) :
      (∑ j,F i j)=s*h*(target (A i) P Q+vr i-ur i) ∧
      (∑ j,two (A i j) (F i j))≤s*h*((P:ℤ)-target (A i) P Q-2*ur i-vr i) := by
    by_cases hi : i∈R
    · obtain ⟨hu0,hv0,_⟩ := hzero i hi
      simp_rw [hfr i hi,hrep i hi,hu0,hv0]
      exact ⟨by simpa using hdtotal,by simpa [h] using htwo⟩
    · simp_rw [hfm i hi,htwomul,←mul_sum]
      constructor
      · rw [(hmarked i hi).1]
        ring
      · have ht := mul_le_mul_of_nonneg_left (hmarked i hi).2 hp.le
        simpa [mul_assoc,mul_left_comm,mul_comm] using ht
  have hcols (j : ix n) :
      (∑ i,F i j)=s*h*(target (fun i=>A i j) P Q+vc j-uc j) ∧
      (∑ i,two (A i j) (F i j))≤s*h*((P:ℤ)-target (fun i=>A i j) P Q-2*uc j-vc j) := by
    constructor
    · simp only [F,sum_add_distrib,←mul_sum,←sum_mul,MyersonSupportZeroBoost.sum_indicator]
      change h*(∑ i,B i j)+h*d j=_
      rw [←mul_add,(hc j).1]
      ring
    · simp only [htwor,sum_add_distrib,←mul_sum,←sum_mul,MyersonSupportZeroBoost.sum_indicator]
      change h*(∑ i,two (A i j) (B i j))+h*two (v j) (d j)≤_
      rw [←mul_add]
      have ht := mul_le_mul_of_nonneg_left (hc j).2 hp.le
      simpa [mul_assoc,mul_left_comm,mul_comm] using ht
  obtain ⟨X,hbX,hrowX,hcolX⟩ := factor_round_scaled A F (s*h) (mul_pos hs hp)
    (fun i=>target (A i) P Q+vr i-ur i)
    (fun j=>target (fun i=>A i j) P Q+vc j-uc j)
    (fun i=>(P:ℤ)-target (A i) P Q-2*ur i-vr i)
    (fun j=>(P:ℤ)-target (fun i=>A i j) P Q-2*uc j-vc j) hcell hrows hcols
  exact ⟨X,hbX,hn,hu,hv,
    fun i=>(line_iff_adjusted (A i) (X i) (ur i) (vr i) P Q (ha i) ((hm.1 i).trans hmod.symm)).2 (hrowX i),
    fun j=>(line_iff_adjusted (fun i=>A i j) (fun i=>X i j) (uc j) (vc j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)).2 (hcolX j)⟩

public theorem complete_scaled (A B : ix n → ix n → ℤ) (R : Finset (ix n))
    (v : ix n → ℤ) (P Q : ℕ) (s : ℤ) (hs : 0<s)
    (ur uc vr vc d : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hR : 0<R.card) (hword : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hzero : ∀ i∈R,ur i=0 ∧ vr i=0 ∧ ∀ j,B i j=0)
    (hb : ∀ i j,0≤B i j ∧ B i j≤s ∧ (A i j=0 → B i j=0))
    (hmarked : ∀ i,i∉R →
      (∑ j,B i j)=s*(target (A i) P Q+vr i-ur i) ∧
      (∑ j,two (A i j) (B i j))≤s*((P:ℤ)-target (A i) P Q-2*ur i-vr i))
    (hd : ∀ j,0≤d j ∧ d j≤s*(R.card:ℤ))
    (hc : ∀ j,(∑ i,B i j)+d j=s*(target (fun i=>A i j) P Q+vc j-uc j) ∧
      (∑ i,two (A i j) (B i j))+two (v j) (d j)≤
       s*((P:ℤ)-target (fun i=>A i j) P Q-2*uc j-vc j))
    (htwo : (∑ j,two (v j) (d j))≤s*(R.card:ℤ)*((P:ℤ)-target v P Q)) :
    Signed A P Q := by
  obtain ⟨X,hX⟩ := complete_scaled_profile A B R v P Q s hs ur uc vr vc d ha hm hmod hR hword hrep hn hu hv hzero hb hmarked hd hc htwo
  exact profile_to_signed A X ur uc vr vc P Q ha hX


-- Exact elimination of the repeated block for fixed integer repairs
-- which vanish on the repeated rows. No prechosen C factor or trim sign.
@[expose] public def deg (a : ix n → ℤ) (P Q : ℕ) (u v : ℤ) := target a P Q+v-u
@[expose] public def cap (a : ix n → ℤ) (P Q : ℕ) (u v : ℤ) := (P:ℤ)-target a P Q-2*u-v
@[expose] public def Projected (A B : ix n → ix n → ℤ) (R : Finset (ix n)) (v : ix n → ℤ)
    (P Q : ℕ) (ur uc vr vc : ix n → ℤ) : Prop :=
  (∀ i j,Bit (A i j) (B i j)) ∧ (∀ i∈R,∀ j,B i j=0) ∧
  (∀ i,i∉R → (∑ j,B i j)=deg (A i) P Q (ur i) (vr i) ∧
    (∑ j,two (A i j) (B i j))≤cap (A i) P Q (ur i) (vr i)) ∧
  (∀ j,deg (fun i=>A i j) P Q (uc j) (vc j)-(R.card:ℤ)≤(∑ i,B i j) ∧
    (∑ i,B i j)≤deg (fun i=>A i j) P Q (uc j) (vc j) ∧
    if v j=2 then
      deg (fun i=>A i j) P Q (uc j) (vc j)-cap (fun i=>A i j) P Q (uc j) (vc j)≤
        (∑ i,B i j)-(∑ i,two (A i j) (B i j))
    else (∑ i,two (A i j) (B i j))≤cap (fun i=>A i j) P Q (uc j) (vc j)) ∧
  (∑ j,two (v j) (deg (fun i=>A i j) P Q (uc j) (vc j)-(∑ i,B i j)))≤
    (R.card:ℤ)*((P:ℤ)-target v P Q)

theorem projected_to_profile (A B : ix n → ix n → ℤ) (R : Finset (ix n)) (v : ix n → ℤ)
    (P Q : ℕ) (ur uc vr vc : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hR : 0<R.card) (hword : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hzero : ∀ i∈R,ur i=0 ∧ vr i=0)
    (hp : Projected A B R v P Q ur uc vr vc) :
    ∃ X,Profile A X ur uc vr vc P Q := by
  let d j := deg (fun i=>A i j) P Q (uc j) (vc j)-(∑ i,B i j)
  have hB (i j : ix n) : 0≤B i j ∧ B i j≤1 ∧ (A i j=0 → B i j=0) := by
    obtain ⟨hb,hz⟩ := hp.1 i j
    exact ⟨by omega,by omega,hz⟩
  have hd (j : ix n) : 0≤d j ∧ d j≤(R.card:ℤ) := by
    have hh := hp.2.2.2.1 j
    dsimp [d]
    omega
  have hc (j : ix n) : (∑ i,B i j)+d j=deg (fun i=>A i j) P Q (uc j) (vc j) ∧
      (∑ i,two (A i j) (B i j))+two (v j) (d j)≤cap (fun i=>A i j) P Q (uc j) (vc j) := by
    have hh := (hp.2.2.2.1 j).2.2
    by_cases hj : v j=2
    · simp [hj] at hh
      simp only [d,two,hj,ite_true] at hh ⊢
      constructor <;> omega
    · simp [hj] at hh
      simp [two,hj,d] at hh ⊢
      exact hh
  apply complete_scaled_profile A B R v P Q 1 (by omega) ur uc vr vc d ha hm hmod hR hword hrep hn hu hv
    (fun i hi=>⟨(hzero i hi).1,(hzero i hi).2,hp.2.1 i hi⟩) hB
  · intro i hi
    simpa [deg,cap] using hp.2.2.1 i hi
  · intro j
    simpa using hd j
  · intro j
    simpa [deg,cap] using hc j
  · simpa [d] using hp.2.2.2.2

theorem profile_to_projected (A X : ix n → ix n → ℤ) (R : Finset (ix n)) (v : ix n → ℤ)
    (P Q : ℕ) (ur uc vr vc : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hrep : ∀ i∈R,A i=v) (hzero : ∀ i∈R,ur i=0 ∧ vr i=0)
    (hp : Profile A X ur uc vr vc P Q) :
    ∃ B,Projected A B R v P Q ur uc vr vc := by
  classical
  let B (i j : ix n) := if i∈R then 0 else X i j
  let d (j : ix n) := ∑ i,if i∈R then X i j else 0
  have hbit (i j : ix n) := hp.1 i j
  have hrow (i : ix n) := (line_iff_adjusted (A i) (X i) (ur i) (vr i) P Q (ha i) ((hm.1 i).trans hmod.symm)).1 (hp.2.2.2.2.1 i)
  have hcol (j : ix n) := (line_iff_adjusted (fun i=>A i j) (fun i=>X i j) (uc j) (vc j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)).1 (hp.2.2.2.2.2 j)
  have hsplit (j : ix n) : (∑ i,B i j)+d j=∑ i,X i j := by
    unfold B d
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈R <;> simp [hi]
  have hdd (j : ix n) : d j=deg (fun i=>A i j) P Q (uc j) (vc j)-(∑ i,B i j) := by
    have hh:=hsplit j
    rw [(hcol j).1] at hh
    unfold deg
    omega
  have hd0 (j : ix n) : 0≤d j := by
    apply sum_nonneg
    intro i _
    have hh := (hbit i j).1
    split <;> omega
  have hd1 (j : ix n) : d j≤(R.card:ℤ) := by
    rw [←MyersonSupportZeroBoost.sum_indicator R]
    apply sum_le_sum
    intro i _
    have hh := (hbit i j).1
    by_cases hi : i∈R <;> simp [hi,I] <;> omega
  have htwoSplit (j : ix n) : (∑ i,two (A i j) (B i j))+two (v j) (d j)=∑ i,two (A i j) (X i j) := by
    have he : two (v j) (d j)=∑ i,if i∈R then two (A i j) (X i j) else 0 := by
      by_cases hj : v j=2
      · simp only [two,hj,ite_true,d]
        apply sum_congr rfl
        intro i _
        by_cases hi : i∈R <;> simp [hi,hrep i,hj]
      · simp only [two,hj,ite_false]
        symm
        apply sum_eq_zero
        intro i _
        by_cases hi : i∈R <;> simp [hi,hrep i,hj]
    rw [he,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈R <;> simp [B,hi,two]
  refine ⟨B,?_,?_,?_,?_,?_⟩
  · intro i j
    by_cases hi : i∈R
    · simp [B,hi,Bit]
    · simpa [B,hi] using hbit i j
  · intro i hi j
    simp [B,hi]
  · intro i hi
    simpa [B,hi,deg,cap] using hrow i
  · intro j
    have h0 := hd0 j
    have h1 := hd1 j
    rw [hdd] at h0 h1
    refine ⟨by omega,by omega,?_⟩
    have he := htwoSplit j
    have hc := (hcol j).2
    rw [←he,hdd] at hc
    by_cases hj : v j=2 <;> simp [two,hj,cap] at hc ⊢
    all_goals try simp only [deg] at hc ⊢
    all_goals omega
  · have he (j : ix n) : two (v j) (d j)=∑ i,if i∈R then two (A i j) (X i j) else 0 := by
      by_cases hj : v j=2
      · simp only [two,hj,ite_true,d]
        apply sum_congr rfl
        intro i _
        by_cases hi : i∈R <;> simp [hi,hrep i,hj]
      · simp only [two,hj,ite_false]
        symm
        apply sum_eq_zero
        intro i _
        by_cases hi : i∈R <;> simp [hi,hrep i,hj]
    simp_rw [←hdd,he]
    rw [sum_comm]
    have hs (i : ix n) : (∑ j,if i∈R then two (A i j) (X i j) else 0)≤I (i∈R)*((P:ℤ)-target v P Q) := by
      by_cases hi : i∈R
      · have hh := (hrow i).2
        rw [hrep i hi,(hzero i hi).1,(hzero i hi).2] at hh
        simpa [I,hi,hrep i hi] using hh
      · simp [I,hi]
    calc
      _ ≤ ∑ i,I (i∈R)*((P:ℤ)-target v P Q) := sum_le_sum (fun i _=>hs i)
      _ = _ := by rw [←sum_mul,MyersonSupportZeroBoost.sum_indicator]

public theorem projected_iff_profile (A : ix n → ix n → ℤ) (R : Finset (ix n)) (v : ix n → ℤ)
    (P Q : ℕ) (ur uc vr vc : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 1) (hmod : ((P:ℤ)-(Q:ℤ))%3=1)
    (hR : 0<R.card) (hword : ∀ j,v j=1 ∨ v j=2) (hrep : ∀ i∈R,A i=v)
    (hn : ∀ i,0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hzero : ∀ i∈R,ur i=0 ∧ vr i=0) :
    (∃ B,Projected A B R v P Q ur uc vr vc) ↔ ∃ X,Profile A X ur uc vr vc P Q := by
  constructor
  · rintro ⟨B,hB⟩
    exact projected_to_profile A B R v P Q ur uc vr vc ha hm hmod hR hword hrep hn hu hv hzero hB
  · rintro ⟨X,hX⟩
    exact profile_to_projected A X R v P Q ur uc vr vc ha hm hmod hrep hzero hX

end MyersonSupportUniformCompletion
#print axioms MyersonSupportUniformCompletion.complete_scaled

#print axioms MyersonSupportUniformCompletion.complete_scaled_profile

#print axioms MyersonSupportUniformCompletion.projected_iff_profile
