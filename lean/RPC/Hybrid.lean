module
public import RPC.Leading
@[expose] public section
/-! A simultaneous lower bound using one isolated label and r dense blocks.
    Inspired by Gemini's hybrid construction, with a sharper finite miss probability. -/
namespace RPC
open Proof Matrix Real Filter Topology
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {g : Fin n → Fin r} {S : Finset (Fin n)} {p : Fin r → ℝ}
  {a : Fin n} {x ε δ u d τ z : ℝ}

def hybrid (g : Fin n → Fin r) (S : Finset (Fin n)) (p : Fin r → ℝ)
    (a : Fin n) (x : ℝ) := clustered g S p + D {a} ∅ x 1

lemma hybrid_start (g : Fin n → Fin r) (a : Fin n) {c : ℝ} (hc : 0 < c) (hx : 0 < x) :
    ∃ hA : (hybrid g S (fun _ => c) a x).PosSemidef,
      tailEigenvalueSum _ hA.1 (r+1) ≤ n := by
  let U : Matrix (Fin n) (Fin r) ℂ :=
    Matrix.of fun i j => if i ∈ S then (if g i = j then 1 else 0) else 0
  let A := hybrid g S (fun _ => c) a x
  let E := D S ∅ 1 1
  have eq : A-E = c⁻¹ • (U * Uᴴ) + D {a} ∅ x 1 := by
    rw [show A = clustered g S (fun _ => c) + D {a} ∅ x 1 by rfl,add_sub_right_comm]
    congr 1
    ext i j
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [E,U,D,clustered,Matrix.mul_apply,hi,hj, diagonal_apply, Finset.sum_ite_eq]
      · have ne : i ≠ j := by rintro rfl; contradiction
        simp [E,U,D,clustered,Matrix.mul_apply,hi,hj,ne]
    · simp [E,U,D,clustered,Matrix.mul_apply,hi, diagonal_apply]
  have hp : (A-E).PosSemidef := by
    rw [eq]
    exact ((posSemidef_self_mul_conjTranspose U).smul (by positivity : 0 ≤ c⁻¹)).add
      (Dpsd _ _ hx one_pos)
  have hE : E.PosSemidef := Dpsd _ _ one_pos one_pos
  have ha : A.PosSemidef := by simpa using hp.add hE
  refine ⟨ha,(tail_le_remainder ha hE hp ?_).trans ?_⟩
  · have subadd (X Y : Matrix (Fin n) (Fin n) ℂ) : (X+Y).rank ≤ X.rank+Y.rank := by
      rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
        mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rw [eq]
    refine (subadd _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [← Matrix.smul_mul]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    · let v := fun i : Fin n => if i = a then (1:ℂ) else 0
      have h : D {a} ∅ x 1 = vecMulVec (fun i => (x:ℂ)*v i) v := by
        ext i j
        by_cases hi : i = a
        · subst i
          by_cases hj : j = a
          · subst j; simp [D,v,vecMulVec]
          simp [D,v,vecMulVec,hj,Ne.symm hj]
        simp [D,v,vecMulVec,diagonal_apply,hi]
      rw [h]
      exact rank_vecMulVec_le _ _
  · unfold E
    rw [Dtrace]
    simpa using (show (S.card:ℝ) ≤ n by exact_mod_cast
      (show S.card ≤ n by simpa using S.card_le_univ))

lemma hybrid_step (hp : ∀ i, 0 < p i) {j : Fin n} (hj : j ∈ S) (ha : a ∉ S) :
    pivotStep (hybrid g S p a x) j = hybrid g (S.erase j) (visit p (g j)) a x := by
  have ne : j ≠ a := by rintro rfl; contradiction
  unfold hybrid
  rw [← clustered_step hp hj]
  have row (i : Fin n) : D {a} ∅ x 1 j i = 0 := by simp [D,diagonal_apply,ne]
  have col (i : Fin n) : D {a} ∅ x 1 i j = 0 := by
    by_cases hi : i = j
    · subst i; exact row j
    simp [D,hi]
  ext i l
  simp [pivotStep,vecMulVec,row,col,add_sub_right_comm]

lemma hybrid_trace :
    (trace (hybrid g S p a x)).re = (trace (clustered g S p)).re + x := by
  simp [hybrid,Dtrace]

lemma hybrid_survive (hd : 0 < d) (hu : 0 < u) (hp : ∀ i, 0 < p i)
    (k : ℕ) (hs : (∑ i, p i)+k ≤ r*d) (hw : Plenty g S (u+k))
    (hR : (hybrid g S p a x).PosSemidef) (ha : a ∉ S) (hr : 1 ≤ r)
    (hx : 0 < x) (hz : 0 < z) (hsmall : x ≤ z*(u*(r+r/d)))
    (ht : (1+ε)*τ < u*(r+r/d)+x) :
    (1+z)⁻¹^k ≤ expectation (failure ε τ) k (hybrid g S p a x) := by
  induction k generalizing p S with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hw hs
    have hf := lt_of_lt_of_le ht (add_le_add_left (clustered_trace hd hu hp hs hw) x)
    rw [expectation.eq_1,failure,hybrid_trace,ite_eq_left hf,pow_zero]
  | succ k ih =>
    have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hr)
    have ht0 : u*(r+r/d) ≤ (trace (clustered g S p)).re :=
      le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg (k+1)))
        (by positivity)) (clustered_trace hd (by positivity) hp
          ((le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) (k+1))).trans hs) hw)
    have ht1 := hsmall.trans (mul_le_mul_of_nonneg_left ht0 hz.le)
    have hT : 0 < (trace (hybrid g S p a x)).re := by
      rw [hybrid_trace]; exact add_pos (lt_of_lt_of_le (by positivity) ht0) hx
    have h0 : hybrid g S p a x ≠ 0 := by intro h; simp [h] at hT
    rw [expectation.eq_2,ite_eq_right h0]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [le_div_iff₀ hT]
    apply le_trans (b:=(trace (clustered g S p)).re * (1+z)⁻¹^k)
    · rw [hybrid_trace,pow_succ,mul_assoc,mul_comm ((1+z)⁻¹^k) ((1+z)⁻¹ * _)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [re_trace_eq_sum_diag,Finset.sum_mul]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hj : j ∈ S
    · have ne : j ≠ a := by rintro rfl; contradiction
      have hf := pivotStep_posSemidef hR j
      rw [hybrid_step hp hj ha] at hf ⊢
      have heq : (hybrid g S p a x j j).re = (clustered g S p j j).re := by
        simp [hybrid,Ddiag,ne]
      rw [heq]
      apply mul_le_mul_of_nonneg_left
      · apply ih (fun i => by unfold visit; have := hp i; split <;> linarith) _ _ hf
        · simp [ha]
        · simp [visit,Finset.sum_add_distrib]
          rw [Nat.cast_succ] at hs
          linarith
        · apply plenty_erase _ hj
          rwa [Nat.cast_succ,← add_assoc] at hw
      · have hpj := hp (g j)
        simp [clustered,hj]; positivity
    · have hh : (clustered g S p j j).re = 0 := by simp [clustered,hj]
      rw [hh,zero_mul]
      exact mul_nonneg (by simp [hybrid,hh,Ddiag]; split <;> linarith)
        (nonneg_risk _ (pivotStep_posSemidef hR j) _ _ _)

/-- An actual finite hard instance, including the strict failure inequality. -/
theorem hybrid_floor {k : ℕ} (hr : 1 ≤ r) (he : 0 < ε) (hz : 0 < z)
    (hgap : (1+ε)*k < (1+z)*((k:ℝ)+r)) (hg : Guarantees (r+1) k ε δ) :
    (1+z)⁻¹^k ≤ δ := by
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  obtain ⟨d,hkd,hd⟩ : ∃ d : ℝ, k/(r:ℝ) < d ∧ (1+ε)*d < (1+z)*(d+1) := by
    have h : (1+ε)*(k/(r:ℝ)) < (1+z)*(k/(r:ℝ)+1) := by
      field_simp
      linarith
    have h' : ∀ᶠ d : ℝ in 𝓝[>] ((k:ℝ)/r), (1+ε)*d < (1+z)*(d+1) :=
      (show ContinuousAt (fun d : ℝ => (1+z)*(d+1)-(1+ε)*d) (k/(r:ℝ)) by fun_prop
        ).continuousWithinAt.eventually (Ioi_mem_nhds (sub_pos.mpr h)) |>.mono (by
          intro y hy
          exact sub_pos.mp hy)
    exact ((eventually_mem_nhdsWithin).and h').exists
  have hdpos : 0 < d := lt_of_le_of_lt (by positivity) hkd
  let v := (1+z)*(1+1/d)
  have hv : 1+ε < v := by unfold v; field_simp; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((((k:ℝ)+1)*v)/(v-(1+ε)))
  rw [div_lt_iff₀ (by linarith : 0 < v-(1+ε))] at hm
  have hkm : (k:ℝ)+1 < m := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ v)
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hmn : k+1 < m := by exact_mod_cast hkm
  let g := fun i : Fin (r*m) => (finProdFinEquiv.symm i).1
  have hrm : r+1 ≤ r*m := by
    have h := Nat.mul_le_mul_left r (show 2 ≤ m by omega)
    omega
  let a : Fin (r*m) := ⟨0,by omega⟩
  let u := (m:ℝ)-((k:ℝ)+1)
  have hu : 0 < u := sub_pos.mpr hkm
  let c := d-(k:ℝ)/r
  have hc : 0 < c := sub_pos.mpr hkd
  let x := z*(u*(r+r/d))
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨hA,ht⟩ := hybrid_start (S:=Finset.univ.erase a) g a hc hx
  have hw : Plenty g (Finset.univ.erase a) (u+k) := by
    apply plenty_erase _ (Finset.mem_univ a)
    rw [show u+k+1 = m by unfold u; ring]
    exact equal_blocks r m
  have hs : (∑ _ : Fin r, c)+(k:ℝ) ≤ r*d := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c]
    field_simp
    exact le_of_eq (by ring)
  have hf : (1+ε)*tailEigenvalueSum _ hA.1 (r+1) < u*(r+r/d)+x := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
    rw [Nat.cast_mul]
    have hh : (1+ε)*(m:ℝ) < u*v := by unfold u; linarith
    unfold x
    rw [show (r:ℝ)+r/d=r*(1+1/d) by ring]
    unfold v at hh
    linarith only [mul_lt_mul_of_pos_left hh hr']
  exact (hybrid_survive hdpos hu (fun _ => hc) k hs hw hA (by simp) hr hx hz le_rfl hf).trans
    (hg _ hA hrm)

/-- For the universal count the rank and confidence terms add. -/
theorem necessary_joint {k : ℕ} (hr : 1 ≤ r) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hg : Guarantees (r+1) k ε δ) :
    r + (-log δ)*(1+(r:ℝ)/k) ≤ k*ε := by
  have hk : (0:ℝ) < k := lt_of_lt_of_le (by positivity) (necessary_rank (by omega) he hd' hg)
  have hl : 0 < -log δ := neg_pos.mpr (Real.log_neg hd hd')
  by_contra! h
  have hgap : (k*ε-r)/((k:ℝ)+r) < -log δ/k := by
    rw [div_lt_div_iff₀ (by positivity) hk]
    field_simp at h
    linarith
  obtain ⟨z,hz0,hz1⟩ := exists_between (max_lt hgap (div_pos hl hk))
  have hz := lt_of_le_of_lt (le_max_right _ _) hz0
  have hw := (div_lt_iff₀ (by positivity : (0:ℝ) < k+r)).mp
    (lt_of_le_of_lt (le_max_left _ _) hz0)
  have hf := hybrid_floor hr he hz (by linarith) hg
  have hb := Real.log_le_log (by positivity) hf
  rw [log_pow,log_inv] at hb
  have hx := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+z)
  linarith [mul_le_mul_of_nonneg_left hx hk.le, (lt_div_iff₀ hk).mp hz1]

theorem least_joint (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) (hd' : δ < 1) :
    (r:ℝ) - 1 + (-log δ) ≤ leastCount r ε δ * ε := by
  cases r with
  | zero => omega
  | succ r =>
    have hg : Guarantees (r+1) (leastCount (r+1) ε δ) ε δ := least_works hr he he1 hd
    have hl : 0 ≤ -log δ := neg_nonneg.mpr (Real.log_neg hd hd').le
    by_cases hz : r = 0
    · subst r
      have h := necessary_log hr he hg
      rw [div_le_iff₀ (Real.log_pos (by linarith : 1 < 1+ε))] at h
      have hv := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1+ε)
      norm_num at h ⊢
      nlinarith [Nat.cast_nonneg (α:=ℝ) (leastCount 1 ε δ)]
    · have h := necessary_joint (by omega) he hd hd' hg
      rw [Nat.cast_succ]
      linarith [mul_nonneg hl (show (0:ℝ) ≤ r/(leastCount (r+1) ε δ:ℝ) by positivity)]

end
end RPC
