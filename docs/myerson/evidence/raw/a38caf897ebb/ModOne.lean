module
public import Final

namespace MyersonSupportModOne
open Finset BigOperators MyersonSupportReserveCut MyersonSupportConcreteReserve MyersonSupportBAssembly MyersonSupportShiftOne
variable {n : ℕ}

def Allowed2 (A : ix n → ix n → ℤ) (σ : Equiv.Perm (ix n)) (i j : ix n) : Prop :=
  Allowed A i j ∧ ¬(σ i=j ∧ A i j=2)

-- No forbidden 2 x 3 rectangle: choose a column not used by either
-- first matching edge. Its two forbidden entries force singleton row zeros.
theorem no_forbidden_two_three (A : ix n → ix n → ℤ) (σ : Equiv.Perm (ix n))
    (i i' j1 j2 j3 : ix n) (hi : i≠i') (h12 : j1≠j2) (h13 : j1≠j3) (h23 : j2≠j3)
    (h : ∀ x, x=i ∨ x=i' → ∀ y, y=j1 ∨ y=j2 ∨ y=j3 → ¬Allowed2 A σ x y) : False := by
  classical
  have hzero (j : ix n) (hj : j=j1 ∨ j=j2 ∨ j=j3) (hs : σ i≠j) (ht : σ i'≠j) :
      A i j=0 ∧ A i' j=0 := by
    constructor
    · by_contra hn
      exact h i (Or.inl rfl) j hj ⟨Or.inl hn,by simp [hs]⟩
    · by_contra hn
      exact h i' (Or.inr rfl) j hj ⟨Or.inl hn,by simp [ht]⟩
  have bad (j k l : ix n) (hj : j=j1 ∨ j=j2 ∨ j=j3)
      (hk : k=j1 ∨ k=j2 ∨ k=j3) (hl : l=j1 ∨ l=j2 ∨ l=j3)
      (hkj : k≠j) (hlj : l≠j) (hkl : k≠l) (hs : σ i≠j) (ht : σ i'≠j) : False := by
    obtain ⟨hz,hz'⟩ := hzero j hj hs ht
    have hn (x : ix n) (hx : x≠j) : A i x≠0 := by
      intro e
      exact h i (Or.inl rfl) j hj ⟨Or.inr ⟨⟨x,hx,e⟩,⟨i',hi.symm,hz'⟩⟩,by simp [hs]⟩
    have hs1 : σ i=k := by
      by_contra e
      exact h i (Or.inl rfl) k hk ⟨Or.inl (hn k hkj),by simp [e]⟩
    have hs2 : σ i=l := by
      by_contra e
      exact h i (Or.inl rfl) l hl ⟨Or.inl (hn l hlj),by simp [e]⟩
    exact hkl (hs1.symm.trans hs2)
  by_cases h1 : σ i=j1
  · by_cases h2 : σ i'=j2
    · exact bad j3 j1 j2 (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) h13 h23 h12 (by rw [h1]; exact h13) (by rw [h2]; exact h23)
    · exact bad j2 j1 j3 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) h12 h23.symm h13 (by rw [h1]; exact h12) h2
  · by_cases h2 : σ i'=j1
    · by_cases h3 : σ i=j2
      · exact bad j3 j1 j2 (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) h13 h23 h12 (by rw [h3]; exact h23) (by rw [h2]; exact h13)
      · exact bad j2 j1 j3 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) h12 h23.symm h13 h3 (by rw [h2]; exact h12)
    · exact bad j1 j2 j3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h12.symm h13.symm h23 h1 h2

theorem second_matching (A : ix n → ix n → ℤ) (σ : Equiv.Perm (ix n))
    (hn : 4≤n) (ha : Residues A) (hm : Margins A 1) :
    ∃ τ : Equiv.Perm (ix n), ∀ i, Allowed2 A σ i (τ i) := by
  classical
  have rowGood (i : ix n) : ∃ j,Allowed2 A σ i j := by
    by_contra! h
    have hz (j : ix n) (hj : j≠σ i) : A i j=0 := by
      by_contra e
      exact h j ⟨Or.inl e,by simp [Ne.symm hj]⟩
    have hs : (∑ j,A i j)=A i (σ i) := by
      rw [←sum_erase_add _ _ (mem_univ (σ i))]
      have he : ∑ j∈univ.erase (σ i),A i j=0 := sum_eq_zero (fun j hj=>hz j (mem_erase.mp hj).1)
      rw [he,zero_add]
    have hh := hm.1 i
    rw [hs] at hh
    have hv := ha i (σ i)
    have h1 : A i (σ i)=1 := by omega
    exact h (σ i) ⟨Or.inl (by omega),by simp [h1]⟩
  have tr_allowed (i j : ix n) : Allowed2 (Tr A) σ.symm j i ↔ Allowed2 A σ i j := by
    unfold Allowed2 Allowed Tr
    rw [Equiv.symm_apply_eq]
    tauto
  have colGood (j : ix n) : ∃ i,Allowed2 A σ i j := by
    by_contra! h
    have hz (i : ix n) (hi : i≠σ.symm j) : A i j=0 := by
      by_contra e
      have hn : σ i≠j := fun he=>hi (σ.eq_symm_apply.mpr he)
      exact h i ⟨Or.inl e,by simp [hn]⟩
    have hs : (∑ i,A i j)=A (σ.symm j) j := by
      rw [←sum_erase_add _ _ (mem_univ (σ.symm j))]
      have he : ∑ i∈univ.erase (σ.symm j),A i j=0 := sum_eq_zero (fun i hi=>hz i (mem_erase.mp hi).1)
      rw [he,zero_add]
    have hh := hm.2 j
    rw [hs] at hh
    have hv := ha (σ.symm j) j
    have h1 : A (σ.symm j) j=1 := by omega
    exact h (σ.symm j) ⟨Or.inl (by omega),by simp [h1]⟩
  let t (i : ix n) := univ.filter (Allowed2 A σ i)
  have hall (S : Finset (ix n)) : S.card≤(S.biUnion t).card := by
    by_contra! hh
    let N := S.biUnion t
    let C := univ \ N
    have hN : N.card<S.card := hh
    have hS : S.card≤n := by simpa using card_le_card (subset_univ S)
    have hC : C.card=n-N.card := by simp [C,card_sdiff]
    have hforb (i : ix n) (hi : i∈S) (j : ix n) (hj : j∈C) : ¬Allowed2 A σ i j := by
      intro he
      exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
    have h2S : 2≤S.card := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<S.card by omega)
      obtain ⟨j,hj⟩ := rowGood i
      have hjN : j∈N := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      have := card_pos.mpr ⟨j,hjN⟩
      omega
    have h2C : 2≤C.card := by
      obtain ⟨j,hj⟩ := card_pos.mp (show 0<C.card by omega)
      obtain ⟨i,hi⟩ := colGood j
      have hin : i∉S := fun he=>hforb i he j hj hi
      have hslt : S.card<n := by
        have hle : S.card≤(univ.erase i).card := card_le_card (fun k hk=>mem_erase.mpr ⟨fun e=>hin (e ▸ hk),mem_univ _⟩)
        simp at hle
        omega
      omega
    have two (T : Finset (ix n)) (ht : 2≤T.card) : ∃ i∈T,∃ j∈T,i≠j := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
      obtain ⟨j,hj⟩ := card_pos.mp (show 0<(T.erase i).card by rw [card_erase_of_mem hi]; omega)
      exact ⟨i,hi,j,(mem_erase.mp hj).2,(mem_erase.mp hj).1.symm⟩
    have three (T : Finset (ix n)) (ht : 3≤T.card) : ∃ i∈T,∃ j∈T,∃ k∈T,i≠j ∧ i≠k ∧ j≠k := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
      obtain ⟨j,hj,k,hk,hjk⟩ := two (T.erase i) (by rw [card_erase_of_mem hi]; omega)
      exact ⟨i,hi,j,(mem_erase.mp hj).2,k,(mem_erase.mp hk).2,(mem_erase.mp hj).1.symm,(mem_erase.mp hk).1.symm,hjk⟩
    by_cases h3C : 3≤C.card
    · obtain ⟨i,hi,i',hi',hne⟩ := two S h2S
      obtain ⟨j,hj,k,hk,l,hl,hjk,hjl,hkl⟩ := three C h3C
      exact no_forbidden_two_three A σ i i' j k l hne hjk hjl hkl (by
        intro x hx y hy
        apply hforb x (by rcases hx with e|e <;> simpa [e])
        rcases hy with e|e|e <;> simpa [e])
    · have h3S : 3≤S.card := by omega
      obtain ⟨j,hj,j',hj',hne⟩ := two C h2C
      obtain ⟨i,hi,k,hk,l,hl,hik,hil,hkl⟩ := three S h3S
      exact no_forbidden_two_three (Tr A) σ.symm j j' i k l hne hik hil hkl (by
        intro x hx y hy he
        exact hforb y (by rcases hy with e|e|e <;> simpa [e]) x (by rcases hx with e|e <;> simpa [e]) ((tr_allowed y x).1 he))
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let τ := Equiv.ofBijective f ⟨hf,(Finite.injective_iff_surjective).mp hf⟩
  exact ⟨τ,fun i=>(mem_filter.mp (hmem i)).2⟩

theorem shifted_neg_cap (v : ix n → ℤ) (w X : ix n → ℤ) (m : ℕ)
    (hn : n=3*m+1) (hv : ∀ i,0≤v i ∧ v i≤2)
    (hw : ∀ i,0≤w i ∧ w i≤2) (hs : ∑ i,w i=2)
    (havoid : ∀ i, v i=0 → w i>0 → ∃ j,j≠i ∧ v j=0)
    (hx : ∀ i,X i=0 ∨ X i=1)
    (hline : ∑ i,(MyersonSupport.lowNeg (MyersonSupport.cat3 (v i))+3*X i)= -2)
    (hround : ∀ k : Fin 3,
      (let g : ℚ := (∑ i, if MyersonSupport.cat3 (v i)=k then
          (-(w i:ℚ)-(MyersonSupport.lowNeg (MyersonSupport.cat3 (v i)):ℚ))/3 else 0)
       g-1 < (MyersonSupport.upperCount (fun i => MyersonSupport.cat3 (v i)) X k:ℚ) ∧
       (MyersonSupport.upperCount (fun i => MyersonSupport.cat3 (v i)) X k:ℚ)<g+1)) :
    ∑ i,max (MyersonSupport.lowNeg (MyersonSupport.cat3 (v i))+3*X i) 0 ≤ (2*m:ℤ) := by
  classical
  let c (i : ix n) := MyersonSupport.cat3 (v i)
  let k := MyersonSupport.lineCount c
  let x := MyersonSupport.upperCount c X
  let a (b : Fin 3) : ℤ := ∑ i, if c i=b then w i else 0
  have hK : k 0+k 1+k 2=(n:ℤ) := by
    have hh := MyersonSupport.line_count_total c
    simpa only [MyersonSupport.fin3_sum,Fintype.card_fin,k] using hh
  have hA : ∀ b, 0≤a b ∧ a b≤2 := by
    intro b
    constructor
    · exact sum_nonneg (fun i _ => by have hh := hw i; split <;> omega)
    · rw [←hs]
      apply sum_le_sum
      intro i _
      have hh := hw i
      split <;> omega
  have haSum : a 0+a 1+a 2=2 := by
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
      by_cases hw0 : w i=0
      · simp [a,hi,hw0]
      · have hw1 : 0<w i := by omega
        obtain ⟨j,hji,hj⟩ := havoid i hz hw1
        have hj0 := (hcnt j).2 hj
        have htwo : 2≤k 0 := by
          calc
            2 = ∑ p∈({i,j}:Finset (ix n)), (if c p=0 then (1:ℤ) else 0) := by rw [sum_insert (by simpa using Ne.symm hji),sum_singleton]; simp [hi,hj0]
            _ ≤ k 0 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => by split <;> norm_num)
        omega
    · simp [hi]
  have hfrac (b : Fin 3) :
      (∑ i, if c i=b then (-(w i:ℚ)-(MyersonSupport.lowNeg (c i):ℚ))/3 else 0) =
      (-(a b:ℚ)-(MyersonSupport.lowNeg b:ℚ)*(k b:ℚ))/3 := by
    have hdiv (i : ix n) : (if c i=b then (-(w i:ℚ)-(MyersonSupport.lowNeg (c i):ℚ))/3 else 0)=(if c i=b then -(w i:ℚ)-(MyersonSupport.lowNeg (c i):ℚ) else 0)/3 := by by_cases h : c i=b <;> simp [h]
    simp_rw [hdiv]
    simp only [div_eq_mul_inv,←sum_mul]
    have hterm (i : ix n) : (if c i=b then -(w i:ℚ)-(MyersonSupport.lowNeg (c i):ℚ) else 0)=
        -(if c i=b then (w i:ℚ) else 0)-(MyersonSupport.lowNeg b:ℚ)*(if c i=b then 1 else 0) := by
      by_cases hh : c i=b <;> simp [hh]
    simp only [hterm,sum_sub_distrib,sum_neg_distrib,←mul_sum,a,k,MyersonSupport.lineCount]
    push_cast
    ring
  have hround' (b : Fin 3) :
      (-(a b:ℚ)-(MyersonSupport.lowNeg b:ℚ)*(k b:ℚ))/3-1 < (x b:ℚ) ∧
      (x b:ℚ)<(-(a b:ℚ)-(MyersonSupport.lowNeg b:ℚ)*(k b:ℚ))/3+1 := by
    have hh := hround b
    change (∑ i, if c i=b then (-(w i:ℚ)-(MyersonSupport.lowNeg (c i):ℚ))/3 else 0)-1 < (x b:ℚ) ∧
      (x b:ℚ)<(∑ i, if c i=b then (-(w i:ℚ)-(MyersonSupport.lowNeg (c i):ℚ))/3 else 0)+1 at hh
    rwa [hfrac] at hh
  have h0 := hround' 0
  have h1 := hround' 1
  have h2 := hround' 2
  norm_num [MyersonSupport.lowNeg] at h0 h1 h2
  have he0 : 3*k 0-a 0-3<3*x 0 := by
    have hh : (3:ℚ)*(k 0:ℚ)-(a 0:ℚ)-3<3*(x 0:ℚ) := by linarith [h0.1]
    exact_mod_cast hh
  have he1 : 2*k 1-a 1-3<3*x 1 := by
    have hh : (2:ℚ)*(k 1:ℚ)-(a 1:ℚ)-3<3*(x 1:ℚ) := by linarith [h1.1]
    exact_mod_cast hh
  have he2 : 3*x 2<k 2-a 2+3 := by
    have hh : (3:ℚ)*(x 2:ℚ)<(k 2:ℚ)-(a 2:ℚ)+3 := by linarith [h2.2]
    exact_mod_cast hh
  have hk0 := cnt_nonneg_line c 0
  have hk1 := cnt_nonneg_line c 1
  have hk2 := cnt_nonneg_line c 2
  have hx0 := MyersonSupport.line_count_bounds c X hx 0
  have hx1 := MyersonSupport.line_count_bounds c X hx 1
  have hx2 := MyersonSupport.line_count_bounds c X hx 2
  have hp := MyersonSupport.profilesNeg c X hx
  change (∑ i,(MyersonSupport.lowNeg (c i)+3*X i))=3*(x 0+x 1+x 2)-3*k 0-2*k 1-k 2 ∧
    (∑ i,max (MyersonSupport.lowNeg (c i)+3*X i) 0)=x 1+2*x 2 at hp
  change (∑ i,(MyersonSupport.lowNeg (c i)+3*X i))= -2 at hline
  change (∑ i,max (MyersonSupport.lowNeg (c i)+3*X i) 0)≤(2*m:ℤ)
  rw [hp.2]
  rw [hline] at hp
  have hkn : (n:ℤ)=3*(m:ℤ)+1 := by exact_mod_cast hn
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


theorem nonzero_modOne (m : ℕ) (hm2 : 2≤m) (A : ix (3*m+1) → ix (3*m+1) → ℤ)
    (ha : Residues A) (hm : Margins A 1) : Within A (4*m+2) := by
  classical
  have row_nz (i : ix (3*m+1)) : ∃ j,A i j≠0 := by
    by_contra! h
    have hh := hm.1 i
    simp [h] at hh
  have col_nz (j : ix (3*m+1)) : ∃ i,A i j≠0 := by
    by_contra! h
    have hh := hm.2 j
    simp [h] at hh
  obtain ⟨σ,hσ⟩ := allowed_matching A row_nz col_nz
  obtain ⟨τ,hτ⟩ := second_matching A σ (by omega) ha hm
  let W (i j : ix (3*m+1)) := MyersonSupport.entry σ i j+MyersonSupport.entry τ i j
  let c (i j : ix (3*m+1)) := MyersonSupport.cat3 (A i j)
  let L := MyersonSupport.lowNeg
  let F (i j : ix (3*m+1)) : ℤ := -W i j-L (c i j)
  let f (i j : ix (3*m+1)) : ℚ := (F i j:ℚ)/3
  have hW (i j : ix (3*m+1)) : 0≤W i j ∧ W i j≤2 := by unfold W MyersonSupport.entry; split <;> split <;> norm_num
  have hWtwo (i j : ix (3*m+1)) (h2 : A i j=2) : W i j≤1 := by
    by_cases hσj : σ i=j <;> by_cases hτj : τ i=j
    · have h := (hτ i).2
      exact False.elim (h ⟨hσj.trans hτj.symm,by rw [hτj]; exact h2⟩)
    · simp [W,MyersonSupport.entry,hσj,hτj]
    · simp [W,MyersonSupport.entry,hσj,hτj]
    · simp [W,MyersonSupport.entry,hσj,hτj]
  have hWr (i : ix (3*m+1)) : ∑ j,W i j=2 := by simp [W,sum_add_distrib,MyersonSupport.entry_row]
  have hWc (j : ix (3*m+1)) : ∑ i,W i j=2 := by simp [W,sum_add_distrib,MyersonSupport.entry_col]
  have hWavoid (i j : ix (3*m+1)) (hz : A i j=0) (hw : 0<W i j) :
      (∃ k,k≠j ∧ A i k=0) ∧ (∃ k,k≠i ∧ A k j=0) := by
    by_cases e : σ i=j
    · have hh := hσ i
      rw [e] at hh
      exact hh.resolve_left (by simp [hz])
    · have e' : τ i=j := by by_contra h; simp [W,MyersonSupport.entry,e,h] at hw
      have hh := (hτ i).1
      rw [e'] at hh
      exact hh.resolve_left (by simp [hz])
  have hlow (i j : ix (3*m+1)) : L (c i j)%3=A i j%3 := by
    have hh : ((c i j).val:ℤ)=A i j%3 := MyersonSupport.cat3_val (A i j)
    rcases MyersonSupport.fin3_cases (c i j) with h|h|h <;> rw [h] at hh ⊢ <;> norm_num [L,MyersonSupport.lowNeg] at hh ⊢ <;> omega
  have hf (i j : ix (3*m+1)) : 0≤f i j ∧ f i j≤1 := by
    have hw := hW i j
    have hv := ha i j
    have hc := MyersonSupport.cat3_val (A i j)
    change ((c i j).val:ℤ)=A i j%3 at hc
    have hF : 0≤F i j ∧ F i j≤3 := by
      rcases MyersonSupport.fin3_cases (c i j) with h|h|h
      · simp [F,L,h,MyersonSupport.lowNeg]; omega
      · simp [F,L,h,MyersonSupport.lowNeg]; omega
      · have hval : A i j=2 := by rw [h] at hc; norm_num at hc; omega
        have ht := hWtwo i j hval
        simp [F,L,h,MyersonSupport.lowNeg]; omega
    have hcast : (0:ℚ)≤(F i j:ℚ) ∧ (F i j:ℚ)≤3 := by exact_mod_cast hF
    dsimp [f]; constructor <;> linarith
  let r (i : ix (3*m+1)) : ℤ := (-2-∑ j,L (c i j))/3
  let s (j : ix (3*m+1)) : ℤ := (-2-∑ i,L (c i j))/3
  have hrd (i : ix (3*m+1)) : 3*r i= -2-∑ j,L (c i j) := by
    have hh := MyersonSupport.sum_mod_three (fun j=>L (c i j)) (A i) (hlow i)
    have hr := hm.1 i
    dsimp [r]
    omega
  have hsd (j : ix (3*m+1)) : 3*s j= -2-∑ i,L (c i j) := by
    have hh := MyersonSupport.sum_mod_three (fun i=>L (c i j)) (fun i=>A i j) (fun i=>hlow i j)
    have hc := hm.2 j
    dsimp [s]
    omega
  have hr (i : ix (3*m+1)) : ∑ j,f i j=(r i:ℚ) := by
    have he : (∑ j,F i j)=3*r i := by
      simp only [F,sum_sub_distrib,sum_neg_distrib,hWr]
      have hh := hrd i
      omega
    simp only [f,div_eq_mul_inv,←sum_mul]
    have hh : (∑ j,(F i j:ℚ))=3*(r i:ℚ) := by exact_mod_cast he
    rw [hh]
    ring
  have hc (j : ix (3*m+1)) : ∑ i,f i j=(s j:ℚ) := by
    have he : (∑ i,F i j)=3*s j := by
      simp only [F,sum_sub_distrib,sum_neg_distrib,hWc]
      have hh := hsd j
      omega
    simp only [f,div_eq_mul_inv,←sum_mul]
    have hh : (∑ i,(F i j:ℚ))=3*(s j:ℚ) := by exact_mod_cast he
    rw [hh]
    ring
  let rn (i : ix (3*m+1)) (k : Fin 3) : ℤ := ∑ j, if c i j=k then F i j else 0
  let cn (j : ix (3*m+1)) (k : Fin 3) : ℤ := ∑ i, if c i j=k then F i j else 0
  have hrf (i : ix (3*m+1)) (k : Fin 3) : (∑ j, if c i j=k then f i j else 0)=(rn i k:ℚ)/3 := by
    have he (j : ix (3*m+1)) : (if c i j=k then f i j else 0)=(if c i j=k then (F i j:ℚ) else 0)/3 := by by_cases h : c i j=k <;> simp [f,h]
    simp only [he,div_eq_mul_inv,←sum_mul]
    congr 1
    simp only [rn,Int.cast_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : c i j=k <;> simp [f,h]
  have hcf (j : ix (3*m+1)) (k : Fin 3) : (∑ i, if c i j=k then f i j else 0)=(cn j k:ℚ)/3 := by
    have he (i : ix (3*m+1)) : (if c i j=k then f i j else 0)=(if c i j=k then (F i j:ℚ) else 0)/3 := by by_cases h : c i j=k <;> simp [f,h]
    simp only [he,div_eq_mul_inv,←sum_mul]
    congr 1
    simp only [cn,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : c i j=k <;> simp [f,h]
  have hrl (i : ix (3*m+1)) (k : Fin 3) :
      ((rn i k/3:ℤ):ℚ)≤(∑ j, if c i j=k then f i j else 0) ∧
      (∑ j, if c i j=k then f i j else 0)≤((rn i k/3:ℤ):ℚ)+1 := by
    rw [hrf]
    have hh := MyersonSupport.quotient_bracket (rn i k) 3 (by norm_num)
    exact ⟨hh.1,hh.2.le⟩
  have hcl (j : ix (3*m+1)) (k : Fin 3) :
      ((cn j k/3:ℤ):ℚ)≤(∑ i, if c i j=k then f i j else 0) ∧
      (∑ i, if c i j=k then f i j else 0)≤((cn j k/3:ℤ):ℚ)+1 := by
    rw [hcf]
    have hh := MyersonSupport.quotient_bracket (cn j k) 3 (by norm_num)
    exact ⟨hh.1,hh.2.le⟩
  obtain ⟨X,hX,hX0,hX1,hXr,hXc,hXl,hXh⟩ :=
    MyersonSupport.category_round c f r s (fun i k=>rn i k/3) (fun j k=>cn j k/3) hf hr hc hrl hcl
  let B (i j : ix (3*m+1)) := L (c i j)+3*X i j
  have hBr (i : ix (3*m+1)) : ∑ j,B i j= -2 := by
    simp only [B,sum_add_distrib,←mul_sum,hXr]
    have hh := hrd i
    omega
  have hBc (j : ix (3*m+1)) : ∑ i,B i j= -2 := by
    simp only [B,sum_add_distrib,←mul_sum,hXc]
    have hh := hsd j
    omega
  have hpr (i : ix (3*m+1)) : ∑ j,max (B i j) 0≤(2*m:ℤ) := by
    refine shifted_neg_cap (A i) (W i) (X i) m rfl (ha i) (hW i) (hWr i) ?_ (hX i) (hBr i) ?_
    · intro j hj hw
      exact (hWavoid i j hj hw).1
    · intro k
      have hh := MyersonSupport.quotient_bracket (rn i k) 3 (by norm_num)
      have hb := hXl i k
      dsimp only at hb
      have he := MyersonSupport.bracket_error (MyersonSupport.upperCount (c i) (X i) k) (rn i k/3) ((rn i k:ℚ)/3) hh hb.1 (by intro h; apply hb.2.1; rw [hrf]; exact h)
      rw [←hrf] at he
      simpa only [f,F,L,c,Int.cast_sub,Int.cast_neg] using he
  have hpc (j : ix (3*m+1)) : ∑ i,max (B i j) 0≤(2*m:ℤ) := by
    refine shifted_neg_cap (fun i=>A i j) (fun i=>W i j) (fun i=>X i j) m rfl (fun i=>ha i j) (fun i=>hW i j) (hWc j) ?_ (fun i=>hX i j) (hBc j) ?_
    · intro i hi hw
      exact (hWavoid i j hi hw).2
    · intro k
      have hh := MyersonSupport.quotient_bracket (cn j k) 3 (by norm_num)
      have hb := hXh j k
      dsimp only at hb
      have he := MyersonSupport.bracket_error (MyersonSupport.upperCount (fun i=>c i j) (fun i=>X i j) k) (cn j k/3) ((cn j k:ℚ)/3) hh hb.1 (by intro h; apply hb.2.1; rw [hcf]; exact h)
      rw [←hcf] at he
      simpa only [f,F,L,c,Int.cast_sub,Int.cast_neg] using he
  obtain ⟨P,Q,hP,hQ,hrep⟩ := MyersonSupport.padded_lift_decompose B (-2) (2*m) (2*m+2)
      (by push_cast; ring) hBr hBc (by push_cast; exact hpr) (by push_cast; exact hpc)
  refine ⟨2*m,2*m+2,by omega,P,Q,hP,hQ,fun i j=>?_⟩
  have he := hrep i j
  change MyersonSupport.countEntry P i j-MyersonSupport.countEntry Q i j=B i j at he
  have hl := hlow i j
  have hv := ha i j
  unfold B at he
  omega

end MyersonSupportModOne
#print axioms MyersonSupportModOne.nonzero_modOne
#print axioms MyersonSupportModOne.second_matching
#print axioms MyersonSupportModOne.shifted_neg_cap

namespace MyersonSupportModOne
open Finset BigOperators MyersonSupportReserveCut MyersonSupportConcreteReserve MyersonSupportBAssembly
variable {n : ℕ}

-- The original statement, not a surrogate over unrestricted integer matrices.
@[expose] public def SupportBound (n K : ℕ) : Prop :=
  ∀ A : ix n → ix n → ZMod 3, MyersonSupport.SemiMagicF3 A →
    ∃ S : Finset (Equiv.Perm (ix n)), ∃ c : Equiv.Perm (ix n) → ZMod 3,
      S.card≤K ∧ (∀ σ∈S,c σ≠0) ∧
      ∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0)

@[expose] public def SharpAt (n K : ℕ) : Prop :=
  SupportBound n K ∧
  ∃ A : ix n → ix n → ZMod 3, MyersonSupport.SemiMagicF3 A ∧
    ∀ (S : Finset (Equiv.Perm (ix n))) (c : Equiv.Perm (ix n) → ZMod 3),
      (∀ σ∈S,c σ≠0) →
      (∀ i j,A i j=∑ σ∈S,c σ*(if σ i=j then 1 else 0)) →
      K≤S.card

public theorem zero_lift (n : ℕ) (hn : 0<n) (A : ix n → ix n → ℤ)
    (ha : Residues A) (h : Margins A 0) : Within A (2*((2*n+2)/3)) := by
  obtain ⟨L,R,hrep,hlen⟩ := MyersonSupport.represent_with_choice A 0
    (by simpa using hn) (by simp [MyersonSupport.ValidChoice])
    (by simpa using h.1) (by simpa using h.2)
  refine ⟨L.length,R.length,?_,L,R,rfl,rfl,?_⟩
  · simp [MyersonSupport.posCap] at hlen
    omega
  · intro i j
    have hh := hrep i j
    have hv := ha i j
    omega

public theorem neg_margin_two (A : ix n → ix n → ℤ) (ha : Residues A)
    (hm : Margins A 2) : Margins (opp A) 1 := by
  have h (v : ix n → ℤ) (hv : ∀ i,0≤v i ∧ v i≤2)
      (hs : (∑ i,v i)%3=2) : (∑ i,(-v i)%3)%3=1 := by
    have he (i : ix n) : v i+(-v i)%3=3*I (v i≠0) := by
      have hi := hv i
      have hh : v i=0 ∨ v i=1 ∨ v i=2 := by omega
      rcases hh with hh|hh|hh <;> norm_num [I,hh]
    have he' : (∑ i,v i)+(∑ i,(-v i)%3)=3*∑ i,I (v i≠0) := by
      rw [←sum_add_distrib,mul_sum]
      exact sum_congr rfl (fun i _ => he i)
    omega
  exact ⟨fun i=>h (A i) (ha i) (hm.1 i),fun j=>h (fun i=>A i j) (fun i=>ha i j) (hm.2 j)⟩

theorem modOne_within (m : ℕ) (hm : 2≤m) (A : ix (3*m+1) → ix (3*m+1) → ℤ)
    (ha : Residues A) (hsm : ∃ s,Margins A s) : Within A (4*m+2) := by
  obtain ⟨s,hs⟩ := hsm
  have hs0 := hs.1 (⟨0,by omega⟩ : ix (3*m+1))
  have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hcases with h|h|h
  · rw [h] at hs
    have hh := zero_lift (3*m+1) (by omega) A ha hs
    have he : 2*((2*(3*m+1)+2)/3)=4*m+2 := by omega
    rwa [he] at hh
  · rw [h] at hs
    exact nonzero_modOne m hm A ha hs
  · rw [h] at hs
    exact within_from_opp A (4*m+2) ha (nonzero_modOne m hm (opp A) (opp_residues A) (neg_margin_two A ha hs))

public theorem field_from_within (n K : ℕ)
    (h : ∀ A : ix n → ix n → ℤ, Residues A → (∃ s,Margins A s) → Within A K) :
    SupportBound n K := by
  intro A ha
  obtain ⟨B,⟨s,hr,hc⟩,hcast⟩ := MyersonSupport.field_integer_lift A ha
  let C (i j : ix n) := B i j%3
  have hC : Residues C := fun i j => by unfold C; omega
  have hmC : Margins C s := by
    constructor
    · intro i
      have he := MyersonSupport.sum_mod_three (C i) (B i) (fun j => by unfold C; omega)
      exact he.trans (hr i)
    · intro j
      have he := MyersonSupport.sum_mod_three (fun i => C i j) (fun i => B i j) (fun i => by unfold C; omega)
      exact he.trans (hc j)
  obtain ⟨P,Q,hK,L,R,hL,hR,hrep⟩ := h C hC ⟨s,hmC⟩
  have hrepB : MyersonSupport.Represents3 B L R := fun i j=>hrep i j
  obtain ⟨S,c,hcard,hc0,hS⟩ := MyersonSupport.signed_to_field_support A B hcast L R hrepB
  exact ⟨S,c,by omega,hc0,hS⟩

public theorem sharp_modOne (m : ℕ) (hm : 2≤m) : SharpAt (3*m+1) (4*m+2) := by
  constructor
  · exact field_from_within _ _ (modOne_within m hm)
  · obtain ⟨A,ha,hL⟩ := MyersonSupportWorkerB.field_lower (3*m+1) (by omega)
    refine ⟨A,ha,?_⟩
    intro S c hc hrep
    have h := hL S c hc hrep
    omega

theorem sharp_modTwo (m : ℕ) (hm : 2≤m) : SharpAt (3*m+2) (4*m+3) :=
  MyersonSupportClassB.sharp_all m hm

-- The only residual in the global sharp conjecture is the nonzero
-- common-residue case for n divisible by 3.
theorem sharp_from_modZero_nonzero
    (h : ∀ (m : ℕ), 2≤m → ∀ A : ix (3*m) → ix (3*m) → ℤ,
      Residues A → Margins A 1 → Within A (4*m)) :
    ∀ n : ℕ, 6≤n → SharpAt n ((4*n+2)/3) := by
  intro n hn
  let m := n/3
  have hm : 2≤m := by dsimp [m]; omega
  have hn' : n=3*m ∨ n=3*m+1 ∨ n=3*m+2 := by dsimp [m]; omega
  rcases hn' with e|e|e
  · rw [e]
    have he : (4*(3*m)+2)/3=4*m := by omega
    rw [he]
    constructor
    · apply field_from_within
      intro A ha hs
      obtain ⟨s,hs⟩ := hs
      have hs0 := hs.1 (⟨0,by omega⟩ : ix (3*m))
      have hh : s=0 ∨ s=1 ∨ s=2 := by omega
      rcases hh with hh|hh|hh
      · rw [hh] at hs
        have h0 := zero_lift (3*m) (by omega) A ha hs
        have eq0 : 2*((2*(3*m)+2)/3)=4*m := by omega
        rwa [eq0] at h0
      · rw [hh] at hs
        exact h m hm A ha hs
      · rw [hh] at hs
        exact within_from_opp A (4*m) ha (h m hm (opp A) (opp_residues A) (neg_margin_two A ha hs))
    · obtain ⟨A,ha,hL⟩ := MyersonSupportWorkerB.field_lower (3*m) (by omega)
      refine ⟨A,ha,?_⟩
      intro S c hc hrep
      have h := hL S c hc hrep
      omega
  · rw [e]
    have he : (4*(3*m+1)+2)/3=4*m+2 := by omega
    rw [he]
    exact sharp_modOne m hm
  · rw [e]
    have he : (4*(3*m+2)+2)/3=4*m+3 := by omega
    rw [he]
    exact sharp_modTwo m hm
end MyersonSupportModOne
#print axioms MyersonSupportModOne.sharp_modOne
#print axioms MyersonSupportModOne.sharp_modTwo
#print axioms MyersonSupportModOne.sharp_from_modZero_nonzero

namespace MyersonSupportModOne
open Finset BigOperators MyersonSupportReserveCut MyersonSupportConcreteReserve MyersonSupportBAssembly

theorem within_from_field_bound (n K : ℕ)
    (h : SupportBound n K) (A : ix n → ix n → ℤ)
    (ha : Residues A) (hsm : ∃ s,Margins A s) : Within A K := by
  obtain ⟨s,hs⟩ := hsm
  let B (i j : ix n) : ZMod 3 := A i j
  have hb : MyersonSupport.SemiMagicF3 B := by
    refine ⟨(s:ZMod 3),?_,?_⟩
    · intro i
      change (∑ j,(A i j:ZMod 3))=(s:ZMod 3)
      rw [←Int.cast_sum]
      apply (ZMod.intCast_eq_intCast_iff' _ _ 3).mpr
      change (∑ j,A i j)%3=s%3
      have hh := hs.1 i
      omega
    · intro j
      change (∑ i,(A i j:ZMod 3))=(s:ZMod 3)
      rw [←Int.cast_sum]
      apply (ZMod.intCast_eq_intCast_iff' _ _ 3).mpr
      change (∑ i,A i j)%3=s%3
      have hh := hs.2 j
      omega
  obtain ⟨S,c,hK,hc,hr⟩ := h B hb
  obtain ⟨L,R,hlen,hrep⟩ := MyersonSupportWorkerB.split_support S c hc
  refine ⟨L.length,R.length,by omega,L,R,rfl,rfl,?_⟩
  intro i j
  have he := (hrep i j).trans (hr i j).symm
  have hf := (ZMod.intCast_eq_intCast_iff' _ _ 3).mp he
  have hv := ha i j
  omega

-- Exact logical equivalence, so the residual is neither stronger nor weaker
-- than the original sharpened assertion (at n>=6).
public theorem global_sharp_iff_residual :
    (∀ n : ℕ,6≤n → SharpAt n ((4*n+2)/3)) ↔
    (∀ (m : ℕ), 2≤m → ∀ A : ix (3*m) → ix (3*m) → ℤ,
      Residues A → Margins A 1 → Within A (4*m)) := by
  constructor
  · intro h m hm A ha hM
    have hh := (h (3*m) (by omega)).1
    have he : (4*(3*m)+2)/3=4*m := by omega
    rw [he] at hh
    exact within_from_field_bound _ _ hh A ha ⟨1,hM⟩
  · exact sharp_from_modZero_nonzero

end MyersonSupportModOne
#print axioms MyersonSupportModOne.within_from_field_bound
#print axioms MyersonSupportModOne.global_sharp_iff_residual
