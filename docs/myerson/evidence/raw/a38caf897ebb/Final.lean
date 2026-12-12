module
public import Resources

namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportLiftBridge MyersonSupportBAssembly MyersonSupportBlockFactor MyersonSupportFixedFactor
variable {n : ℕ}

-- Uniform completion of the actual identical rows. The marked bits are fixed;
-- integer U,V are never rounded. No cyclic row-degree construction is needed.
theorem complete_repeated (A B : ix n → ix n → ℤ) (R : Finset (ix n))
    (v : ix n → ℤ) (m : ℕ) (ur uc vr vc d : ix n → ℤ)
    (ha : Residues A) (hm : Margins A 0) (hR : 0 < R.card)
    (hword : ∀ j, v j=1 ∨ v j=2) (hrep : ∀ i∈R, A i=v)
    (hn : ∀ i,0≤ur i ∧ 0≤uc i ∧ 0≤vr i ∧ 0≤vc i)
    (hu : (∑ i,ur i)=∑ j,uc j) (hv : (∑ i,vr i)=∑ j,vc j)
    (hzero : ∀ i∈R, ur i=0 ∧ vr i=0 ∧ ∀ j,B i j=0)
    (hb : ∀ i j,0≤B i j ∧ B i j≤1 ∧ (A i j=0 → B i j=0))
    (hmarked : ∀ i, i∉R →
      (∑ j,B i j)=target (A i) (2*m+3) (2*m)+vr i-ur i ∧
      (∑ j,two (A i j) (B i j))≤((2*m+3:ℕ):ℤ)-target (A i) (2*m+3) (2*m)-2*ur i-vr i)
    (hd : ∀ j,0≤d j ∧ d j≤(R.card:ℤ))
    (hc : ∀ j, (∑ i,B i j)+d j=target (fun i=>A i j) (2*m+3) (2*m)+vc j-uc j ∧
      (∑ i,two (A i j) (B i j))+two (v j) (d j)≤
       ((2*m+3:ℕ):ℤ)-target (fun i=>A i j) (2*m+3) (2*m)-2*uc j-vc j)
    (htwo : (∑ j,two (v j) (d j))≤(R.card:ℤ)*
      (((2*m+3:ℕ):ℤ)-target v (2*m+3) (2*m))) :
    Within A (4*m+3) := by
  classical
  let h : ℤ := R.card
  let P : ℕ := 2*m+3
  let Q : ℕ := 2*m
  have hp : 0<h := by dsimp [h]; exact_mod_cast hR
  have hmod : ((P:ℤ)-(Q:ℤ))%3=0 := by dsimp [P,Q]; push_cast; omega
  have htr (i : ix n) := target_exact (A i) P Q (ha i) ((hm.1 i).trans hmod.symm)
  have htc (j : ix n) := target_exact (fun i=>A i j) P Q (fun i=>ha i j) ((hm.2 j).trans hmod.symm)
  have heq : (∑ i,target (A i) P Q) = ∑ j,target (fun i=>A i j) P Q := by
    have hr := sum_congr (s₁:=univ) rfl (fun i _=>htr i)
    have hc' := sum_congr (s₁:=univ) rfl (fun j _=>htc j)
    rw [←mul_sum,sum_sub_distrib,sum_add_distrib] at hr hc'
    have hs : (∑ i,∑ j,mass (A i j))=(∑ j,∑ i,mass (A i j)) := sum_comm
    omega
  have hrowB (i : ix n) :
      (∑ j,B i j)+I (i∈R)*target v P Q=target (A i) P Q+vr i-ur i := by
    by_cases hi : i∈R
    · obtain ⟨hu0,hv0,hb0⟩ := hzero i hi
      simp [hb0,I,hi,hrep i hi,hu0,hv0]
    · simpa [I,hi,P,Q] using (hmarked i hi).1
  have hsumRow := sum_congr (s₁:=univ) rfl (fun i _=>hrowB i)
  have hsumCol := sum_congr (s₁:=univ) rfl (fun j _=>(hc j).1)
  rw [sum_add_distrib,←sum_mul,MyersonSupportZeroBoost.sum_indicator,sum_sub_distrib,sum_add_distrib] at hsumRow
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib] at hsumCol
  have hswap : (∑ i,∑ j,B i j)=(∑ j,∑ i,B i j) := sum_comm
  have hdtotal : (∑ j,d j)=h*target v P Q := by
    change (∑ j,d j)=(R.card:ℤ)*target v (2*m+3) (2*m)
    dsimp [P,Q] at heq hsumRow
    omega
  let F (i j : ix n) := h*B i j+I (i∈R)*d j
  have hfr (i : ix n) (hi : i∈R) (j : ix n) : F i j=d j := by
    simp [F,(hzero i hi).2.2 j,I,hi]
  have hfm (i : ix n) (hi : i∉R) (j : ix n) : F i j=h*B i j := by simp [F,I,hi]
  have hcell (i j : ix n) : 0≤F i j ∧ F i j≤h ∧ (A i j=0 → F i j=0) := by
    by_cases hi : i∈R
    · rw [hfr i hi j]
      refine ⟨(hd j).1,(hd j).2,?_⟩
      rw [hrep i hi]
      rcases hword j with e|e <;> simp [e]
    · rw [hfm i hi j]
      exact ⟨mul_nonneg hp.le (hb i j).1,
        by simpa using mul_le_mul_of_nonneg_left (hb i j).2.1 hp.le,
        fun e=>by rw [(hb i j).2.2 e,mul_zero]⟩
  have htwomul (a x : ℤ) : two a (h*x)=h*two a x := by
    unfold two
    split <;> simp
  have htwor (i j : ix n) :
      two (A i j) (F i j)=h*two (A i j) (B i j)+I (i∈R)*two (v j) (d j) := by
    by_cases hi : i∈R
    · rw [hfr i hi j,(hzero i hi).2.2 j,hrep i hi]
      simp [two,I,hi]
    · rw [hfm i hi j,htwomul]
      simp [I,hi]
  have hrows (i : ix n) :
      (∑ j,F i j)=h*(target (A i) P Q+vr i-ur i) ∧
      (∑ j,two (A i j) (F i j))≤h*((P:ℤ)-target (A i) P Q-2*ur i-vr i) := by
    by_cases hi : i∈R
    · obtain ⟨hu0,hv0,_⟩ := hzero i hi
      simp_rw [hfr i hi,hrep i hi,hu0,hv0]
      exact ⟨by simpa using hdtotal,by simpa [P,Q,h] using htwo⟩
    · simp_rw [hfm i hi,htwomul,←mul_sum]
      exact ⟨congrArg (fun x:ℤ=>h*x) (hmarked i hi).1,
        mul_le_mul_of_nonneg_left (hmarked i hi).2 hp.le⟩
  have hcols (j : ix n) :
      (∑ i,F i j)=h*(target (fun i=>A i j) P Q+vc j-uc j) ∧
      (∑ i,two (A i j) (F i j))≤h*((P:ℤ)-target (fun i=>A i j) P Q-2*uc j-vc j) := by
    constructor
    · simp only [F,sum_add_distrib,←mul_sum,←sum_mul,MyersonSupportZeroBoost.sum_indicator]
      change h*(∑ i,B i j)+h*d j=_
      rw [←mul_add,(hc j).1]
    · simp only [htwor,sum_add_distrib,←mul_sum,←sum_mul,MyersonSupportZeroBoost.sum_indicator]
      change h*(∑ i,two (A i j) (B i j))+h*two (v j) (d j)≤_
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (hc j).2 hp.le
  exact ⟨P,Q,by dsimp [P,Q]; omega,
    fixed_profile_scaled_to_signed A F h hp P Q ur uc vr vc ha
      (fun i=>(hm.1 i).trans hmod.symm) (fun j=>(hm.2 j).trans hmod.symm)
      hn hu hv hcell hrows hcols⟩

-- Extract the small-size exclusion and actual maximum marked multiplicity.
theorem canonical_marked_bound (A : ix n → ix n → ℤ) (h : Canonical A) :
    ∃ r c u v, WeakCert A r c ∧ WeakCert (Tr (opp A)) u v ∧
      4≤cnt c 2 ∧ 12≤repeatCount A r c ∧
      0≤(n:ℤ)-repeatCount A r c ∧ (n:ℤ)-repeatCount A r c≤(n:ℤ)-12 := by
  obtain ⟨r,c,u,v,h1,h2,hJ,hR,hf,hF,hh⟩ := h
  have hrep := h1.2.2.2.2.2.2.1
  have hle := repeatCount_le_size A r c
  exact ⟨r,c,u,v,h1,h2,hf,by omega,by omega,by omega⟩

end MyersonSupportNested
#print axioms MyersonSupportNested.complete_repeated
#print axioms MyersonSupportNested.canonical_marked_bound


namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportBlockFactor MyersonSupportFixedFactor
variable {n : ℕ}

theorem column_target_in (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (hrep : ∀ i∈R,∀ j,A i j=word c j) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (ha : Residues A) (hm : Margins A 0)
    (j : ix n) (hj : c j=2) :
    3*target (fun i=>A i j) (2*m+3) (2*m)=(R.card:ℤ)+2*markCnt A R j 1+markCnt A R j 2+3 ∧
    2*target (fun i=>A i j) (2*m+3) (2*m)-markCnt A R j 1 ≤ ((2*m+3:ℕ):ℤ) := by
  have ht := MyersonSupportZeroBoost.positive_line (fun i=>A i j) m hn (fun i=>ha i j) (hm.2 j)
  have h1 := col_count A R c hrep j 1
  have h2 := col_count A R c hrep j 2
  have h0 := col_count A R c hrep j 0
  simp [word,hj,I] at h0 h1 h2
  have hmass : (∑ i,base (A i j))=2*cnt (fun i=>A i j) 1+cnt (fun i=>A i j) 2 := by
    unfold cnt
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have h := ha i j
    have e : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
    rcases e with e|e|e <;> norm_num [base,I,e]
  rw [hmass,h1,h2] at ht
  have hs := color_sum (fun i=>A i j) (fun i=>ha i j)
  rw [h1,h2] at hs
  have hmod := hm.2 j
  rw [hs] at hmod
  have hsum := markCnt_total A R j ha
  have hz := markCnt_nn A R j 0
  have ha1 := markCnt_nn A R j 1
  push_cast at ht ⊢
  omega

noncomputable def nearOneCol (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (j : ix n) : ℤ :=
  by classical exact ∑ i,I (Marked A r c i ∧ Near (A i) c ∧ A i j=1)

theorem nearOne_bounds (A : ix n → ix n → ℤ) (r c : ix n → ℤ) (j : ix n) :
    0 ≤ nearOneCol A r c j ∧ nearOneCol A r c j ≤ markCnt A (ordRows A r c) j 1 ∧
    markCnt A (ordRows A r c) j 1-nearOneCol A r c j ≤
      (n:ℤ)-repeatCount A r c-nearCount A r c ∧
    (c j=2 → nearOneCol A r c j=0) := by
  classical
  have he (i : ix n) : i∉ordRows A r c ↔ Marked A r c i := not_congr (ordRows_mem A r c i)
  refine ⟨sum_nonneg (fun i _=>(ind_bounds _).1),?_,?_,?_⟩
  · unfold nearOneCol markCnt
    apply sum_le_sum
    intro i _
    by_cases h : Marked A r c i <;> by_cases hn : Near (A i) c <;>
      by_cases h1 : A i j=1 <;> simp [I,he,h,hn,h1]
  · have hp (i : ix n) : I (i∉ordRows A r c ∧ A i j=1)-I (Marked A r c i ∧ Near (A i) c ∧ A i j=1) ≤
        I (Marked A r c i)-I (Marked A r c i ∧ Near (A i) c) := by
      by_cases h : Marked A r c i <;> by_cases hn : Near (A i) c <;>
        by_cases h1 : A i j=1 <;> simp [I,he,h,hn,h1]
    have hs := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hp i)
    rw [sum_sub_distrib,sum_sub_distrib,marked_count] at hs
    exact hs
  · intro hj
    unfold nearOneCol
    apply sum_eq_zero
    intro i _
    by_cases hn : Near (A i) c
    · have h1 := hn.2.2.1
      have hb : I (c j=2 ∧ A i j=1) ≤ inColor (A i) c 1 :=
        single_le_sum (fun k _=>(ind_bounds (c k=2 ∧ A i k=1)).1) (mem_univ j)
      have hnot : A i j≠1 := by intro e; simp [I,hj,e] at hb; omega
      simp [I,hn,hnot]
    · simp [I,hn]

theorem row_repair_total (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ) (m : ℕ)
    (M : MarkedProfiles A R c m) :
    (∀ i,0 ≤ M.ur i ∧ 0 ≤ M.vr i) ∧
      (∑ i,M.ur i) ≤ ((lowRows A R).card:ℤ) := by
  classical
  have h0 (i : ix n) : 0 ≤ M.ur i ∧ 0 ≤ M.vr i := by
    by_cases e : i∈R
    · rw [(M.ordinaryZero i e).2.1,(M.ordinaryZero i e).2.2]; simp
    · exact ⟨(M.rowQuotas i e).2.2.1,(M.rowQuotas i e).2.2.2.2.1⟩
  refine ⟨h0,?_⟩
  rw [←MyersonSupportZeroBoost.sum_indicator (lowRows A R)]
  apply sum_le_sum
  intro i _
  by_cases e : 0 < M.ur i
  · have hi := (M.positiveShort i e).1
    have hR : i∉R := by intro h; have := (M.ordinaryZero i h).2.1; omega
    have hu := (M.rowQuotas i hR).2.2.2.1
    simp [I,hi,hu]
  · have := (h0 i).1
    have := (ind_bounds (i∈lowRows A R)).1
    omega

-- Marked row uniform weight on its outside ones, with a common exact
-- factorial denominator. Integer U,V have already been fixed.
theorem fractional_outside_ones (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ)
    (m : ℕ) (ha : Residues A) (M : MarkedProfiles A R c m) :
    ∃ F : ix n → ix n → ℤ, ∃ x : ix n → ℤ,
      (∀ i, x i=if i∈R then 0 else M.x i-inColor (A i) c 1) ∧
      (∀ i,0 ≤ x i) ∧
      (∀ i j, 0 ≤ F i j ∧ F i j ≤ (n.factorial:ℤ)*I (i∉R ∧ c j≠2 ∧ A i j=1)) ∧
      (∀ i,rowLoad F i=(n.factorial:ℤ)*x i) ∧
      (∀ i j,i∉R → c j≠2 → A i j=1 →
        (outColor (A i) c 1 ≥ inColor (A i) c 1-1 → (n.factorial:ℤ) ≤ 3*F i j) ∧
        (Near (A i) c → 3*F i j=2*(n.factorial:ℤ)+3*((n.factorial:ℤ)/outColor (A i) c 1))) := by
  classical
  let D : ℤ := n.factorial
  let a (i : ix n) := outColor (A i) c 1
  let x (i : ix n) := if i∈R then 0 else M.x i-inColor (A i) c 1
  let F (i j : ix n) := I (i∉R ∧ c j≠2 ∧ A i j=1)*(D/a i*x i)
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.factorial_pos n
  have hxa (i : ix n) : 0 ≤ x i ∧ x i ≤ a i ∧ a i ≤ (n:ℤ) := by
    have h0 := outColor_nn (A i) c 0
    have h1 := outColor_nn (A i) c 1
    have h2 := outColor_nn (A i) c 2
    have ht := outColor_total (A i) c (ha i)
    have hs := split_color (A i) c 1
    have hf := cnt_nn c 2
    by_cases e : i∈R
    · simp [x,e]; dsimp [a]; omega
    · have h := M.rowQuotas i e
      simp [x,e]; dsimp [a]; omega
  have hdiv (i : ix n) (hi : 0 < a i) : D/a i*a i=D := by
    have hb := (hxa i).2.2
    have hd := Nat.dvd_factorial (show 0 < (a i).toNat by omega) (show (a i).toNat ≤ n by omega)
    have hh : ((a i).toNat:ℤ) ∣ D := Int.ofNat_dvd.mpr hd
    rw [Int.toNat_of_nonneg hi.le] at hh
    exact Int.ediv_mul_cancel hh
  have hw (i : ix n) : 0 ≤ D/a i*x i ∧ D/a i*x i ≤ D := by
    have h := hxa i
    have ha0 : 0 ≤ a i := by omega
    have hd0 := Int.ediv_nonneg hD.le ha0
    refine ⟨mul_nonneg hd0 h.1,?_⟩
    by_cases he : a i=0
    · have hx0 : x i=0 := by omega
      simp [hx0,hD.le]
    · calc
        D/a i*x i ≤ D/a i*a i := mul_le_mul_of_nonneg_left h.2.1 hd0
        _ = D := hdiv i (by omega)
  refine ⟨F,x,fun _=>rfl,fun i=>(hxa i).1,?_,?_,?_⟩
  · intro i j
    have h := hw i
    change 0 ≤ F i j ∧ F i j ≤ D*I (i∉R ∧ c j≠2 ∧ A i j=1)
    by_cases e : i∉R ∧ c j≠2 ∧ A i j=1 <;> simp [F,I,e,h.1,h.2]
  · intro i
    have hs : (∑ j,I (i∉R ∧ c j≠2 ∧ A i j=1))=if i∈R then 0 else a i := by
      by_cases e : i∈R <;> simp [I,e,a,outColor]
    unfold rowLoad F
    rw [←sum_mul,hs]
    by_cases e : i∈R
    · simp [x,e]
    · rw [if_neg e]
      by_cases h0 : a i=0
      · have hx0 : x i=0 := by have := hxa i; omega
        simp [h0,hx0]
      · have hd := hdiv i (by have := hxa i; omega)
        calc
          a i*(D/a i*x i)=(D/a i*a i)*x i := by ring
          _=D*x i := by rw [hd]
  · intro i j hi hc ha1
    have h1 : 1 ≤ a i := by
      have hb : I (c j≠2 ∧ A i j=1) ≤ outColor (A i) c 1 :=
        single_le_sum (fun k _=>(ind_bounds (c k≠2 ∧ A i k=1)).1) (mem_univ j)
      simp [I,hc,ha1] at hb
      exact hb
    have hd := hdiv i (by omega)
    have hd0 := Int.ediv_nonneg hD.le (show 0 ≤ a i by omega)
    have he : F i j=D/a i*x i := by simp [F,I,hi,hc,ha1]
    constructor
    · intro hg
      have hx := M.goodOne i hi hg
      have hxa' : a i ≤ 3*x i := by simpa [a,x,hi] using hx
      have hh := mul_le_mul_of_nonneg_left hxa' hd0
      rw [he]
      nlinarith
    · intro hN
      have hn := near_counts (A i) c (ha i) hN
      have hn1 := hN.2.2.1
      have hx := (M.nearOne i hi hN).1
      have hxe : 3*x i=2*a i+3 := by dsimp [x,a]; rw [if_neg hi,hn1]; omega
      rw [he]
      calc
        3*(D/a i*x i)=D/a i*(3*x i) := by ring
        _=D/a i*(2*a i+3) := by rw [hxe]
        _=2*D+3*(D/a i) := by rw [mul_add,show D/a i*(2*a i)=2*(D/a i*a i) by ring,hd]; ring

end MyersonSupportNested
#print axioms MyersonSupportNested.column_target_in
#print axioms MyersonSupportNested.nearOne_bounds
#print axioms MyersonSupportNested.fractional_outside_ones

namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportBlockFactor MyersonSupportFixedFactor
variable {n : ℕ}

def outsideDemand (A : ix n → ix n → ℤ) (R : Finset (ix n)) (c : ix n → ℤ) (m : ℕ)
    (M : MarkedProfiles A R c m) (K : ColumnRepairs A R c m M) (j : ix n) : ℤ :=
  target (fun i=>A i j) (2*m+3) (2*m)+K.vc j-K.uc j-colLoad M.X j

set_option maxHeartbeats 1500000 in
theorem outside_ones_round (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hm6 : 6 ≤ m)
    (ha : Residues A) (hm : Margins A 0)
    (r c u v : ix n → ℤ)
    (h1 : WeakCert A r c) (h2 : WeakCert (Tr (opp A)) u v)
    (hJ : ∀ j, u j≠0 ∧ repeated (Tr (opp A) j) v → c j=2)
    (hR : ∀ i, r i≠0 ∧ repeated (A i) c → v i≠2)
    (hf4 : 4 ≤ cnt c 2)
    (hhit : hitCount A c v ≤ repeatCount (Tr (opp A)) u v-3*cnt v 2+1)
    (M : MarkedProfiles A (ordRows A r c) c m)
    (K : ColumnRepairs A (ordRows A r c) c m M) :
    ∃ B : ix n → ix n → ℤ,
      (∀ i j,0 ≤ B i j ∧ B i j ≤ I (i∉ordRows A r c ∧ c j≠2 ∧ A i j=1)) ∧
      (∀ i,i∉ordRows A r c → rowLoad B i=M.x i-inColor (A i) c 1) ∧
      (∀ j,c j≠2 → 0 ≤ outsideDemand A (ordRows A r c) c m M K j-colLoad B j ∧
        outsideDemand A (ordRows A r c) c m M K j-colLoad B j ≤ ((ordRows A r c).card:ℤ)) := by
  classical
  let R := ordRows A r c
  let h : ℤ := R.card
  let f := cnt c 2
  let s := cnt v 2
  let j0 := repeatCount (Tr (opp A)) u v
  let rr := (n:ℤ)-h
  let q : ℤ := (lowRows A R).card
  let r0 := rr-nearCount A r c
  let b := badCount A r c v
  let D : ℤ := n.factorial
  let aN := (n:ℤ)-f-1
  let d := outsideDemand A R c m M K
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.factorial_pos n
  have hh : h=repeatCount A r c := ordRows_card A r c
  have h3 : 3*f ≤ h := by rw [hh]; exact h1.2.2.2.2.2.2.1
  have hrep (i : ix n) (hi : i∈R) (k : ix n) : A i k=word c k :=
    ((ordRows_mem A r c i).1 hi).2 k
  have hth := canonical_thresholds A m hn hm6 ha hm r c u v h1 h2 hJ hR hf4 hhit
  dsimp at hth
  rw [←hh] at hth
  change f ≤ (m:ℤ) ∧ 1 ≤ rr ∧ 2*q+5 ≤ 2*(m:ℤ)+3 ∧
    0 ≤ (n:ℤ)-f-3*q-7 ∧ 0 ≤ 3*((n:ℤ)-f)-2*j0-9*q-13 ∧
    (h<2*(m:ℤ)+3 → 6*q ≤ h-3*f+6 ∧ 3*f-1 ≤ h-r0 ∧ s+3*b+8 ≤ h-r0) at hth
  have hqT : q+s ≤ rr := by
    have hp := lowRows_T_bound A r c u v ha h2 hJ hR
    rw [←hh] at hp
    exact hp
  have hs : 1 ≤ s := h2.2.2.2.1
  have hj : 3*s ≤ j0 := h2.2.2.2.2.2.2.1
  have hjf : j0 ≤ f := secCols_le_primary A c u v hJ
  have hf : 4 ≤ f := hf4
  have hnear0 : 0 ≤ nearCount A r c := sum_nonneg (fun i _=>(ind_bounds _).1)
  have haN : 0 < aN := by dsimp [aN]; omega
  have hdiv0 := Int.ediv_nonneg hD.le haN.le
  have hdivle := Int.ediv_mul_le D (show aN≠0 by omega)
  have hur := row_repair_total A R c m M
  have hu (j : ix n) : K.uc j ≤ q := by
    have he : K.uc j ≤ ∑ k,K.uc k := single_le_sum (fun k _=>(K.caps k).1) (mem_univ j)
    rw [K.sumU] at he
    exact le_trans he hur.2
  obtain ⟨F,x,hx,hxn,hF,hrow,hweight⟩ := fractional_outside_ones A R c m ha M
  have hFn (i j : ix n) : 0 ≤ F i j ∧ F i j ≤ D*I (i∉R ∧ c j≠2 ∧ A i j=1) := hF i j
  have hFzero (i j : ix n) (he : ¬(i∉R ∧ c j≠2 ∧ A i j=1)) : F i j=0 := by
    have h := hFn i j
    simp [I,he] at h
    omega
  have hTnoTrim (i : ix n) (hi : v i=2) (k : ix n) : M.X i k=M.X0 i k := by
    have hin := inColor_total (A i) c (ha i)
    have hout := outColor_total (A i) c (ha i)
    have hzero := T_zero_count A c v i hi
    have hone := (secCols_inColor A c u v ha hJ i).1 hi
    have hsplit := split_color (A i) c 2
    have h0 := inColor_nn (A i) c 0
    have h1 := outColor_nn (A i) c 1
    have hcnt : cnt (A i) 2 ≤ f-2 := by dsimp [f,j0,s] at *; omega
    exact M.noTrimSmallTwo i hcnt k
  have hM (i : ix n) : i∉R ↔ Marked A r c i := not_congr (ordRows_mem A r c i)
  let badOne (k : ix n) : ℤ := ∑ i,I (i∉R ∧ A i k=1 ∧ (v i=2 ∨ Bad A r c v i))
  have hbad (k : ix n) :
      badOne k+3*(colLoad M.X0 k-colLoad M.X k) ≤ s+3*b := by
    have hp (i : ix n) :
      I (i∉R ∧ A i k=1 ∧ (v i=2 ∨ Bad A r c v i))+3*(M.X0 i k-M.X i k) ≤
        I (v i=2)+3*I (Bad A r c v i) := by
      have h0 := M.rawBits i k
      have h1 := M.trimBits i k
      by_cases he : M.X i k=M.X0 i k
      · by_cases ht : v i=2 <;> by_cases hb : Bad A r c v i <;>
          by_cases hm : i∉R ∧ A i k=1 <;> simp [I,he,ht,hb,hm] <;> omega
      · have ht : v i≠2 := fun ht=>he (hTnoTrim i ht k)
        have hlt : M.X i k<M.X0 i k := by omega
        have htrim := M.trimBad i k hlt
        have hcell : i∉R ∧ A i k=2 := by
          by_contra h
          change 0 ≤ M.X0 i k ∧ M.X0 i k ≤ I (i∉R ∧ A i k=2) at h0
          rw [show I (i∉R ∧ A i k=2)=0 by simp [I,h]] at h0
          omega
        have hb : Bad A r c v i := ⟨(hM i).1 hcell.1,ht,htrim⟩
        have hone : A i k≠1 := by omega
        change 0 ≤ M.X0 i k ∧ M.X0 i k ≤ I (i∉R ∧ A i k=2) at h0
        rw [show I (i∉R ∧ A i k=2)=1 by simp [I,hcell]] at h0
        simp [I,ht,hb,hone]
        omega
    have hsum := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hp i)
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib] at hsum
    exact hsum
  have hnearT (i : ix n) (hN : Near (A i) c) : v i≠2 := by
    intro he
    have hc := (secCols_inColor A c u v ha hJ i).1 he
    have hz := hN.2.2.1
    omega
  have hnearBad (i : ix n) (hN : Near (A i) c) : ¬Bad A r c v i := by
    intro he
    have h0 := outColor_nn (A i) c 1
    have h1 := hN.2.2.1
    have h2 := he.2.2
    omega
  have hcolW (k : ix n) (hk : c k≠2) :
      D*(d k-h) ≤ colLoad F k ∧ colLoad F k ≤ D*d k := by
    let a := markCnt A R k 1
    let z := nearOneCol A r c k
    let e := colLoad M.X0 k-colLoad M.X k
    have hnb := nearOne_bounds A r c k
    rw [←hh] at hnb
    change 0 ≤ z ∧ z ≤ a ∧ a-z ≤ r0 ∧ (c k=2 → z=0) at hnb
    have hc0 := markCnt_total A R k ha
    have hc1 := markCnt_nn A R k 0
    have hc2 := markCnt_nn A R k 2
    have hc3 := markCnt_nn A R k 1
    have haR : a ≤ rr := by dsimp [a,rr]; omega
    have ht := (column_target_out A R c hrep m hn ha hm k hk).1
    have hrc := M.roundedCol k
    change markCnt A R k 2-2 ≤ 3*colLoad M.X0 k ∧ 3*colLoad M.X0 k ≤ markCnt A R k 2+3 at hrc
    have he0 : 0 ≤ e := sub_nonneg.mpr (sum_le_sum (fun i _=>(M.trimBits i k).2))
    have hcap := K.caps k
    simp [residualCap,hk] at hcap
    have hdl : 2*h+2*a-3*K.uc k ≤ 3*d k := by
      dsimp [d,outsideDemand,e,a,h] at *
      omega
    have hdu : 3*(d k-h) ≤ 2*a-h+8+3*e := by
      dsimp [d,outsideDemand,e,a,h] at *
      omega
    have hW0 : 0 ≤ colLoad F k := sum_nonneg (fun i _=>(hFn i k).1)
    have hW1 : colLoad F k ≤ D*a := by
      unfold a markCnt colLoad
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      simpa [hk] using (hFn i k).2
    by_cases high : 2*(m:ℤ)+3 ≤ h
    · have hy0 : 0 ≤ colLoad M.X k := sum_nonneg (fun i _=>(M.trimBits i k).1)
      have hdh : d k ≤ h := by dsimp [d,outsideDemand]; omega
      have hda : a ≤ d k := by
        have hU := hu k
        dsimp [rr] at *
        omega
      exact ⟨le_trans (mul_nonpos_of_nonneg_of_nonpos hD.le (by omega)) hW0,
        le_trans hW1 (mul_le_mul_of_nonneg_left hda hD.le)⟩
    · obtain ⟨hq,hgap,hgapB⟩ := hth.2.2.2.2.2 (by omega)
      have hbad' := hbad k
      have hlow : D*(a-badOne k+z) ≤ 3*colLoad F k := by
        have hp (i : ix n) :
          D*(I (i∉R ∧ A i k=1)-I (i∉R ∧ A i k=1 ∧ (v i=2 ∨ Bad A r c v i))+
            I (Marked A r c i ∧ Near (A i) c ∧ A i k=1)) ≤ 3*F i k := by
          by_cases he : i∉R ∧ A i k=1
          · have hwt := hweight i k he.1 hk he.2
            have hm := (hM i).1 he.1
            by_cases hn : Near (A i) c
            · have ht := hnearT i hn
              have hb := hnearBad i hn
              have hh := hwt.2 hn
              have hd0 := Int.ediv_nonneg hD.le (outColor_nn (A i) c 1)
              simp [I,he,hm,hn,ht,hb]
              linarith
            · by_cases hb : v i=2 ∨ Bad A r c v i
              · have hf := (hFn i k).1
                simp [I,he,hm,hn,hb,hf]
              · have ht : v i≠2 := fun ht=>hb (Or.inl ht)
                have hnb : ¬Bad A r c v i := fun h=>hb (Or.inr h)
                have hg : outColor (A i) c 1 ≥ inColor (A i) c 1-1 := by
                  by_contra h
                  exact hnb ⟨hm,ht,by omega⟩
                have hh := hwt.1 hg
                simp [I,he,hm,hn,hb]
                exact hh
          · have hzero := hFzero i k (by tauto)
            have hn : ¬(Marked A r c i ∧ Near (A i) c ∧ A i k=1) := by
              intro h
              exact he ⟨(hM i).2 h.1,h.2.2⟩
            have hb : ¬(i∉R ∧ A i k=1 ∧ (v i=2 ∨ Bad A r c v i)) := by tauto
            simp [I,he,hn,hzero,hb]
        have hsum := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hp i)
        simp_rw [mul_add,mul_sub] at hsum
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum] at hsum
        change D*a-D*badOne k+D*z ≤ 3*colLoad F k at hsum
        nlinarith only [hsum]
      have hupper : 3*colLoad F k ≤ D*(3*a-z)+3*(D/aN)*z := by
        have hp (i : ix n) :
          3*F i k ≤ D*(3*I (i∉R ∧ A i k=1)-I (Marked A r c i ∧ Near (A i) c ∧ A i k=1))+
            3*(D/aN)*I (Marked A r c i ∧ Near (A i) c ∧ A i k=1) := by
          by_cases he : i∉R ∧ A i k=1
          · have hm := (hM i).1 he.1
            by_cases hn : Near (A i) c
            · have hh := (hweight i k he.1 hk he.2).2 hn
              have hc := (near_counts (A i) c (ha i) hn).2.2.2
              rw [show outColor (A i) c 1=aN from hc] at hh
              simp [I,he,hm,hn]
              linarith
            · have hh := (hFn i k).2
              simp [I,he,hm,hn,hk,he.1,he.2] at hh ⊢
              linarith
          · have hz := hFzero i k (by tauto)
            have hn : ¬(Marked A r c i ∧ Near (A i) c ∧ A i k=1) := by
              intro h
              exact he ⟨(hM i).2 h.1,h.2.2⟩
            simp [I,he,hn,hz]
        have hsum := sum_le_sum (s:=univ) (fun i (_:i∈univ)=>hp i)
        rw [←mul_sum,sum_add_distrib] at hsum
        simp_rw [mul_sub,←mul_assoc] at hsum
        rw [sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at hsum
        change 3*colLoad F k ≤ (D*3)*a-D*z+3*(D/aN)*z at hsum
        nlinarith only [hsum]
      have hza : z ≤ aN := by dsimp [aN,rr] at *; omega
      have hdivz := mul_le_mul_of_nonneg_left hza hdiv0
      have hU := hu k
      change badOne k+3*e ≤ s+3*b at hbad'
      have hlin1 : 3*(d k-h) ≤ a-badOne k+z := by omega
      have hlin2 : 3*a-z+3 ≤ 3*d k := by omega
      have hmul1 := mul_le_mul_of_nonneg_left hlin1 hD.le
      have hmul2 := mul_le_mul_of_nonneg_left hlin2 hD.le
      constructor <;> nlinarith only [hmul1,hmul2,hlow,hupper,hdivz,hdivle]
  let C (i k : ix n) := I (i∉R ∧ c k≠2 ∧ A i k=1)
  let lc (k : ix n) := if c k=2 then 0 else max 0 (d k-h)
  let uc (k : ix n) := if c k=2 then 0 else d k
  have hcols (k : ix n) : D*lc k ≤ colLoad F k ∧ colLoad F k ≤ D*uc k := by
    by_cases hk : c k=2
    · have hz : colLoad F k=0 := by unfold colLoad; apply sum_eq_zero; intro i _; exact hFzero i k (by simp [hk])
      simp [lc,uc,hk,hz]
    · have hc := hcolW k hk
      have h0 : 0 ≤ colLoad F k := sum_nonneg (fun i _=>(hFn i k).1)
      simp only [lc,uc,hk,if_false]
      constructor
      · rcases le_total 0 (d k-h) with h|h
        · rw [max_eq_right h]; exact hc.1
        · rw [max_eq_left h,mul_zero]; exact h0
      · exact hc.2
  have hblock : ∀ k : Unit,D*(0:ℤ) ≤ blockLoad (fun _ : ix n=>()) F k ∧
      blockLoad (fun _ : ix n=>()) F k ≤ D*(∑ i,x i) := by
    intro k
    cases k
    unfold blockLoad
    simp only [if_true]
    have he : (∑ j,colLoad F j)=D*(∑ i,x i) := by
      unfold colLoad
      rw [sum_comm,mul_sum]
      exact sum_congr rfl (fun i _=>hrow i)
    rw [he]
    simp [mul_nonneg hD.le (sum_nonneg (fun i _=>hxn i))]
  obtain ⟨B,hB,hr,hc,hb⟩ := round_blocks (fun _ : ix n=>()) F D hD C
    x x lc uc (fun _=>0) (fun _=>∑ i,x i) ⟨hxn,by intro k; by_cases e:c k=2 <;> simp [lc,e],by simp⟩
    hFn (fun i=>by have he : rowLoad F i=D*x i := hrow i; rw [he]; exact ⟨le_rfl,le_rfl⟩) hcols hblock
  refine ⟨B,hB,?_,?_⟩
  · intro i hi
    have h := hr i
    rw [hx i,if_neg hi] at h
    omega
  · intro k hk
    have hck := hc k
    simp [lc,uc,hk] at hck
    change 0 ≤ d k-colLoad B k ∧ d k-colLoad B k ≤ h
    omega

end MyersonSupportNested
#print axioms MyersonSupportNested.outside_ones_round


namespace MyersonSupportNested
open Finset BigOperators MyersonSupportReserveCut MyersonSupportBAssembly MyersonSupportLiftBridge MyersonSupportBlockFactor MyersonSupportFixedFactor
variable {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem canonical_general_lift (A : ix n → ix n → ℤ) (m : ℕ)
    (hn : (n:ℤ)=3*(m:ℤ)+2) (hm6 : 6 ≤ m)
    (ha : Residues A) (hm : Margins A 0) (hcan : Canonical A) :
    Within A (4*m+3) := by
  classical
  obtain ⟨r,c,u,v,h1,h2,hJ,hR,hf4,hF,hhit⟩ := hcan
  let R := ordRows A r c
  let h : ℤ := R.card
  let f := cnt c 2
  let rr := (n:ℤ)-h
  have hh : h=repeatCount A r c := ordRows_card A r c
  have h3 : 3*f ≤ h := by rw [hh]; exact h1.2.2.2.2.2.2.1
  have hRpos : 0 < R.card := by
    have hp : 0 < h := by omega
    change 0 < (R.card:ℤ) at hp
    exact_mod_cast hp
  have hrep (i : ix n) (hi : i∈R) : A i=word c := by
    funext j
    exact ((ordRows_mem A r c i).1 hi).2 j
  have hth := canonical_thresholds A m hn hm6 ha hm r c u v h1 h2 hJ hR hf4 hhit
  dsimp at hth
  rw [←hh] at hth
  have hf : f%3=1 := h1.2.2.2.2.1
  obtain ⟨M⟩ := make_marked_profiles A R c m hn hm6 ha hm ⟨hf4,hth.1,hf⟩ hth.2.2.1
  obtain ⟨K⟩ := canonical_repairs A m hn hm6 ha hm r c u v h1 h2 hJ hR hf4 hF hhit M
  obtain ⟨W,hW,hWr,hWc⟩ := outside_ones_round A m hn hm6 ha hm r c u v h1 h2 hJ hR hf4 hhit M K
  let C (i j : ix n) := I (i∉R ∧ c j=2 ∧ A i j=1)
  let B (i j : ix n) := M.X i j+W i j+C i j
  let d (j : ix n) := if c j=2 then
      target (fun i=>A i j) (2*m+3) (2*m)-markCnt A R j 1-colLoad M.X j
    else outsideDemand A R c m M K j-colLoad W j
  have hWz (i j : ix n) (he : ¬(i∉R ∧ c j≠2 ∧ A i j=1)) : W i j=0 := by
    have h := hW i j
    change 0 ≤ W i j ∧ W i j ≤ I (i∉R ∧ c j≠2 ∧ A i j=1) at h
    rw [show I (i∉R ∧ c j≠2 ∧ A i j=1)=0 by simp [I,he]] at h
    omega
  have hX (i j : ix n) : 0 ≤ M.X i j ∧ M.X i j ≤ I (i∉R ∧ A i j=2) := by
    have h0 := M.rawBits i j
    have h1 := M.trimBits i j
    exact ⟨h1.1,le_trans h1.2 h0.2⟩
  have hXz (i j : ix n) (he : ¬(i∉R ∧ A i j=2)) : M.X i j=0 := by
    have h := hX i j
    rw [show I (i∉R ∧ A i j=2)=0 by simp [I,he]] at h
    omega
  have hBzero (i : ix n) (hi : i∈R) (j : ix n) : B i j=0 := by
    have h1 := hXz i j (by simp [hi])
    have h2 := hWz i j (by simp [hi])
    simp [B,C,h1,h2,I,hi]
  have hbits (i j : ix n) : 0 ≤ B i j ∧ B i j ≤ 1 ∧ (A i j=0 → B i j=0) := by
    have h1 := hX i j
    have h2 := hW i j
    change 0 ≤ W i j ∧ W i j ≤ I (i∉R ∧ c j≠2 ∧ A i j=1) at h2
    have ha0 := ha i j
    have e : A i j=0 ∨ A i j=1 ∨ A i j=2 := by omega
    rcases e with e|e|e <;> by_cases hi : i∈R <;> by_cases hj : c j=2 <;>
      simp [B,C,I,e,hi,hj] at h1 h2 ⊢ <;> omega
  have htwo (i j : ix n) : two (A i j) (B i j)=M.X i j := by
    by_cases e : A i j=2
    · have hz := hWz i j (by intro h; omega)
      have hn : A i j≠1 := by omega
      simp [two,e,B,C,I,hz,hn]
    · rw [hXz i j (by intro h; exact e h.2)]
      simp [two,e]
  have hrow (i : ix n) (hi : i∉R) :
      (∑ j,B i j)=target (A i) (2*m+3) (2*m)+M.vr i-M.ur i ∧
      (∑ j,two (A i j) (B i j))≤((2*m+3:ℕ):ℤ)-target (A i) (2*m+3) (2*m)-2*M.ur i-M.vr i := by
    have hw := hWr i hi
    change rowLoad W i=M.x i-inColor (A i) c 1 at hw
    have hc : (∑ j,C i j)=inColor (A i) c 1 := by simp [C,inColor,hi]
    have hq := M.rowQuotas i hi
    constructor
    · unfold B
      rw [sum_add_distrib,sum_add_distrib,hc]
      change rowLoad M.X i+rowLoad W i+inColor (A i) c 1=_
      omega
    · simp_rw [htwo]
      exact hq.2.2.2.2.2.2.2
  have hY (j : ix n) (hj : c j=2) :
      markCnt A R j 2-2 ≤ 3*colLoad M.X j ∧ 3*colLoad M.X j ≤ markCnt A R j 2+3 := by
    have he : colLoad M.X j=colLoad M.X0 j := by
      unfold colLoad
      exact sum_congr rfl (fun i _=>M.preserveC i j hj)
    rw [he]
    exact M.roundedCol j
  have haH (j : ix n) (hj : c j=2) : markCnt A R j 1 ≤ h := by
    by_cases high : 2*(m:ℤ)+3 ≤ h
    · have ht := markCnt_total A R j ha
      have h0 := markCnt_nn A R j 0
      have h2 := markCnt_nn A R j 2
      omega
    · have hb := nearOne_bounds A r c j
      have hz := hb.2.2.2 hj
      have hgap := (hth.2.2.2.2.2 (by omega)).2.1
      rw [←hh] at hb
      change markCnt A R j 1 ≤ h
      have hb' : markCnt A R j 1-nearOneCol A r c j ≤ (n:ℤ)-h-nearCount A r c := hb.2.2.1
      omega
  have hdC (j : ix n) (hj : c j=2) :
      (h-markCnt A R j 1) ≤ 3*d j ∧
        3*d j ≤ h-markCnt A R j 1+5 := by
    have ht := (column_target_in A R c (fun i hi j=>congrFun (hrep i hi) j) m hn ha hm j hj).1
    have hy := hY j hj
    simp [d,hj]
    omega
  have hd (j : ix n) : 0 ≤ d j ∧ d j ≤ h := by
    by_cases hj : c j=2
    · have hb := hdC j hj
      have hh' := haH j hj
      have ha0 := markCnt_nn A R j 1
      omega
    · simpa [d,hj,h] using hWc j hj
  have hcol (j : ix n) :
      (∑ i,B i j)+d j=target (fun i=>A i j) (2*m+3) (2*m)+K.vc j-K.uc j ∧
      (∑ i,two (A i j) (B i j))+two (word c j) (d j)≤
       ((2*m+3:ℕ):ℤ)-target (fun i=>A i j) (2*m+3) (2*m)-2*K.uc j-K.vc j := by
    have he : (∑ i,B i j)=colLoad M.X j+colLoad W j+∑ i,C i j := by
      unfold B colLoad
      rw [sum_add_distrib,sum_add_distrib]
    rw [he]
    simp_rw [htwo]
    change _ ∧ colLoad M.X j+two (word c j) (d j)≤_
    by_cases hj : c j=2
    · have hz : colLoad W j=0 := by unfold colLoad; exact sum_eq_zero (fun i _=>hWz i j (by simp [hj]))
      have hc : (∑ i,C i j)=markCnt A R j 1 := by simp [C,markCnt,hj]
      have hk := K.zeroC j hj
      have ht := (column_target_in A R c (fun i hi j=>congrFun (hrep i hi) j) m hn ha hm j hj).2
      simp [hc,hz,hk.1,hk.2,word,hj,two,d]
      omega
    · have hc : (∑ i,C i j)=0 := by simp [C,I,hj]
      have hk := K.caps j
      simp [residualCap,hj] at hk
      simp [hc,word,hj,two,d,outsideDemand]
      omega
  have hv : ∀ j,word c j=1 ∨ word c j=2 := by intro j; unfold word; split <;> simp
  obtain ⟨i,hi⟩ := card_pos.mp hRpos
  have hwordA : ∀ j,0 ≤ word c j ∧ word c j ≤ 2 := by intro j; rcases hv j with e|e <;> omega
  have hwordM : (∑ j,word c j)%3=0 := by rw [←hrep i hi]; exact hm.1 i
  have hword2 : cnt (word c) 2=f := by
    unfold cnt f
    apply sum_congr rfl
    intro j _
    by_cases e : c j=2 <;> simp [word,e,I]
  have hword0 : cnt (word c) 0=0 := by
    unfold cnt
    apply sum_eq_zero
    intro j _
    rcases hv j with e|e <;> simp [I,e]
  have hcap := (MyersonSupportZeroBoost.positive_line (word c) m hn hwordA hwordM).2
  change 3*((2*m+3:ℕ):ℤ)-3*target (word c) (2*m+3) (2*m)=cnt (word c) 2+2*cnt (word c) 0+2 at hcap
  rw [hword2,hword0] at hcap
  have hsumC : 3*(∑ j,two (word c j) (d j)) ≤ (h+5)*f := by
    rw [mul_sum,show f=(∑ j,I (c j=2)) by rfl,mul_sum]
    apply sum_le_sum
    intro j _
    by_cases e : c j=2
    · have he := (hdC j e).2
      have h0 := markCnt_nn A R j 1
      simp [word,e,two,I]
      omega
    · simp [word,e,two,I]
  have htotal : (∑ j,two (word c j) (d j)) ≤ h*
      (((2*m+3:ℕ):ℤ)-target (word c) (2*m+3) (2*m)) := by
    have he := congrArg (fun x:ℤ=>h*x) hcap
    have hhf : 5*f ≤ 2*h := by omega
    nlinarith only [hsumC,he,hhf]
  have hnonneg := (row_repair_total A R c m M).1
  exact complete_repeated A B R (word c) m M.ur K.uc M.vr K.vc d ha hm hRpos hv hrep
    (fun i=>⟨(hnonneg i).1,(K.caps i).1,(hnonneg i).2,(K.caps i).2.1⟩)
    K.sumU.symm K.sumV.symm
    (fun i hi=>⟨(M.ordinaryZero i hi).2.1,(M.ordinaryZero i hi).2.2,hBzero i hi⟩)
    hbits hrow hd hcol htotal

end MyersonSupportNested

namespace MyersonSupportClassB
open MyersonSupportReserveCut MyersonSupportBAssembly
public theorem sharp_all (m : ℕ) (hm : 2≤m) : Sharp m := by
  by_cases hs : m≤3
  · exact sharp_small m hm hs
  by_cases h4 : m=4
  · simpa [h4] using sharp_m4
  by_cases h5 : m=5
  · simpa [h5] using sharp_m5
  apply sharp_from_nested m hm
  intro A ha hmA hcan
  exact MyersonSupportNested.canonical_general_lift A m (by push_cast; ring) (by omega) ha hmA hcan
end MyersonSupportClassB
#print axioms MyersonSupportNested.canonical_general_lift
#print axioms MyersonSupportClassB.sharp_all
