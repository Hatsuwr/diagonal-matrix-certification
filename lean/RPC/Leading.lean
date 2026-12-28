module
public import RPC.Least
public import RPC.Clusters
@[expose] public section
/-! Sharp leading terms in two complementary asymptotic regimes. -/
namespace RPC
open Real Filter Topology
noncomputable section
variable {r : ℕ} {ε δ b : ℝ}

theorem least_lower (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ < 1) :
    max ((r:ℝ)/ε) (-log δ/log (1+ε)) ≤ leastCount r ε δ := by
  exact max_le (necessary_rank hr he hd1 (least_works hr he he1 hd))
    (necessary_log hr he (least_works hr he he1 hd))

def overhead (b : ℝ) := 15+4*exp b*(1+b)

/-- Uniform even if the tolerance is arbitrarily small. -/
theorem confidence_window (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : 0 < δ) (hd1 : δ < 1) (hb : 1 ≤ b) :
    leastCount r ε δ * log (1+ε) ≤
      (1+2/b)*(-log δ)+overhead b*r := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hb' : 0 < b := by linarith
  let M := 2*exp b-1
  have hm : 1 < M := by unfold M; linarith [add_one_le_exp b]
  have hmb : log ((1+M)/2)=b := by
    rw [show (1+M)/2=exp b by unfold M; ring, log_exp]
  let θ := b/(1+b)
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ < 1 := by unfold θ; rw [div_lt_one (by positivity)]; linarith
  let q := θ*ε
  have hq : 0 < q := mul_pos ht he
  have hqe : q < ε := by unfold q; nlinarith
  let c := log (1+q)
  let L := log (2/δ)
  let u := log (1+ε)
  have hu : 0 < u := log_pos (by linarith)
  have hu1 : u ≤ 1 := by unfold u; linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+ε)]
  have hc : 0 < c := log_pos (by linarith)
  have hL : 0 < L := log_pos (by rw [lt_div_iff₀ hd]; linarith)
  have hL' : L ≤ 1+(-log δ) := by
    unfold L
    rw [log_div (by norm_num) hd.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  let D := speed r q M-speed r q ε
  have hrate := speed_rate hr hq hqe
  have hd0 : 0 ≤ D := sub_nonneg.mpr (hrate.mono le_rfl (he1.trans hm.le))
  have hd2 : D ≤ r*(2*exp b*(1+b)) := by
    refine (speed_gap r he he1 hm ht ht').trans_eq ?_
    unfold M θ
    rw [show 1-b/(1+b)=1/(1+b) by field_simp;ring]
    field_simp
    ring
  have huc : u ≤ (1+1/b)*c := by
    have h := log_fraction he ht ht'
    change θ*u ≤ c at h
    unfold θ at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
    field_simp
    linarith
  have hib : 1/b ≤ 1 := (div_le_one hb').mpr hb
  have hden : (D+L)/c*u ≤ (1+1/b)*(D+L) := by
    exact (mul_le_mul_of_nonneg_left huc (by positivity : 0 ≤ (D+L)/c)).trans_eq (by field_simp)
  have h := least_rate hr he he1 hd hd1.le hm hc hrate
  rw [hmb] at h
  change (leastCount r ε δ : ℝ) ≤ 2*r+2+(8*r+L)/b+(D+L)/c at h
  calc
    _ ≤ (2*r+2+(8*r+L)/b+(D+L)/c)*u := mul_le_mul_of_nonneg_right h hu.le
    _ ≤ 2*r+2+(8*r+L)/b+(1+1/b)*(D+L) := by
      rw [add_mul (2*r+2+(8*r+L)/b)]
      exact add_le_add (mul_le_of_le_one_right (by positivity) hu1) hden
    _ ≤ _ := by
      have hr0 : (0:ℝ) ≤ r := by positivity
      have hl := mul_le_mul_of_nonneg_left hL' (show 0 ≤ 1+2/b by positivity)
      have hr8 := mul_le_mul_of_nonneg_left hib hr0
      have hd' := mul_le_mul_of_nonneg_right hib hd0
      unfold overhead
      simp only [div_eq_mul_inv] at *
      linarith only [hl,hr8,hd',hd2,hr',hib]

lemma tiny_clock (he : 0 < ε) (he1 : ε ≤ 1) :
    ε*(F 7-F ε) ≤ 1+14*sqrt ε := by
  let x := sqrt ε
  have hx : 0 < x := sqrt_pos.mpr he
  have hx2 : x^2 = ε := sq_sqrt he.le
  have hx1 : ε ≤ x := by nlinarith
  have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<7)
  have h2 := log_le_sub_one_of_pos (one_div_pos.mpr hx)
  rw [one_div,log_inv] at h2
  have h3 : log ε = 2*log x := by rw [← hx2, log_pow]; norm_num
  have h4 : ε*x⁻¹=x := by rw [← hx2];field_simp
  unfold F
  change _ ≤ 1+14*x
  rw [h3]
  have ht : ε*(1/ε)=1 := by field_simp
  linarith only [ht,mul_le_mul_of_nonneg_left h1 he.le,mul_le_mul_of_nonneg_left h2 he.le,hx1,h4,he,hx]

def rankCost (b e l : ℝ) :=
  4*e+(8+2*l)*e/log 4+(1+14*sqrt e+2*b*l)*(1+(1+e)/b)

theorem rank_window (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : 0 < δ) (hd1 : δ ≤ 1/2) (hb : 1 ≤ b) :
    leastCount r ε δ * ε/r ≤ rankCost b ε (-log δ/r) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have hb0 : 0 < b := by linarith
  let a := (r:ℝ)*ε/b
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < a/(r+a*((1+ε)/ε)) := by positivity
  have h := least_rate hr he he1 hd (by linarith) (show (1:ℝ)<7 by norm_num)
    hc (fixed_rate hr he ha)
  norm_num at h
  have hL : log (2/δ) ≤ 2*(-log δ) := by
    have hl := Real.log_le_log hd hd1
    rw [one_div, log_inv] at hl
    rw [log_div (by norm_num) hd.ne']
    linarith
  have hm : 0 < log 4 := log_pos (by norm_num)
  have H₁ : (2*r+2)*(ε/r) ≤ 4*ε := by field_simp; linarith
  have H₂ : (8*r+log (2/δ))/log 4*(ε/r) ≤ (8+2*(-log δ/r))*ε/log 4 := by
    field_simp
    linarith
  have H₃ : (a*F 7-a*F ε+log (2/δ))/(a/(r+a*((1+ε)/ε)))*(ε/r) ≤
      (1+14*sqrt ε+2*b*(-log δ/r))*(1+(1+ε)/b) := by
    calc
      _ = (ε*(F 7-F ε)+b*(log (2/δ)/r))*(1+(1+ε)/b) := by
        rw [div_div_eq_mul_div]
        unfold a
        field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply add_le_add (tiny_clock he he1)
        rw [show 2*b*(-log δ/r) = b*((2*(-log δ))/r) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL hr0.le) hb0.le
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ε/r)).trans ?_
  rw [add_mul,add_mul (2*(r:ℝ)+2)]
  exact add_le_add (add_le_add H₁ H₂) H₃

lemma tune {z : ℝ} (hz : 1 < z) : ∃ b : ℝ, 1 ≤ b ∧ 1+2/b < z := by
  refine ⟨1+2/(z-1),?_,?_⟩
  · have := sub_pos.mpr hz
    exact le_add_of_nonneg_right (by positivity)
  · have := sub_pos.mpr hz
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    field_simp
    linarith

/-- A single universal budget K with K log(1+ε) / log(1/δ) tending to one
    whenever the rank is little-o of the log risk. No tolerance limit is needed. -/
theorem confidence_leading {r : ℕ → ℕ} {e d : ℕ → ℝ}
    (hr : ∀ i, 1 ≤ r i) (he : ∀ i, 0 < e i) (he1 : ∀ i, e i ≤ 1)
    (hd : ∀ i, 0 < d i) (hd1 : ∀ i, d i < 1)
    (h : Tendsto (fun i => (r i : ℝ)/(-log (d i))) atTop (𝓝 0)) :
    Tendsto (fun i => (leastCount (r i) (e i) (d i) : ℝ) * log (1+e i)/(-log (d i)))
      atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun z hz => ?_,fun z hz => ?_⟩
  · refine Eventually.of_forall (fun i => hz.trans_le ?_)
    have hl := (max_le_iff.mp (least_lower (hr i) (he i) (he1 i) (hd i) (hd1 i))).2
    rw [div_le_iff₀ (log_pos (by linarith [he i]))] at hl
    rwa [one_le_div (neg_pos.mpr (log_neg (hd i) (hd1 i)))]
  · obtain ⟨b,hb,hz'⟩ := tune hz
    have ht : Tendsto (fun i => (1+2/b)+overhead b*((r i:ℝ)/(-log (d i)))) atTop
        (𝓝 (1+2/b)) := by
      simpa using (h.const_mul (overhead b)).const_add (1+2/b)
    filter_upwards [ht.eventually (gt_mem_nhds hz')] with i hi
    have h' := confidence_window (hr i) (he i) (he1 i) (hd i) (hd1 i) hb
    refine lt_of_le_of_lt ?_ hi
    have hd' := neg_pos.mpr (log_neg (hd i) (hd1 i))
    rw [div_le_iff₀ hd',add_mul,mul_assoc (overhead b),div_mul_cancel₀ _ hd'.ne']
    exact h'

/-- Sharp leading term for high accuracy with log risk little-o of rank. -/
theorem rank_leading {r : ℕ → ℕ} {e d : ℕ → ℝ}
    (hr : ∀ i, 1 ≤ r i) (he : ∀ i, 0 < e i) (he1 : ∀ i, e i ≤ 1)
    (hd : ∀ i, 0 < d i) (hd1 : ∀ i, d i ≤ 1/2)
    (h : Tendsto (fun i => -log (d i)/(r i:ℝ)) atTop (𝓝 0))
    (h0 : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun i => (leastCount (r i) (e i) (d i):ℝ) * e i/(r i:ℝ)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun z hz => ?_,fun z hz => ?_⟩
  · refine Eventually.of_forall (fun i => hz.trans_le ?_)
    have hl := (max_le_iff.mp (least_lower (hr i) (he i) (he1 i) (hd i)
      (by linarith [hd1 i]))).1
    have hr' : 0 < (r i:ℝ) := by exact_mod_cast (show 0 < r i from hr i)
    rw [one_le_div hr']
    exact (div_le_iff₀ (he i)).mp hl
  · obtain ⟨b,hb,hz'⟩ := tune hz
    have hb' : 0 < b := by linarith
    have hzz : rankCost b 0 0 < z := by
      simp [rankCost]
      rw [div_eq_mul_inv] at hz'
      linarith [inv_pos.mpr hb']
    have hc : ContinuousAt (fun p : ℝ × ℝ => rankCost b p.1 p.2) (0,0) := by
      unfold rankCost
      fun_prop (disch := positivity)
    have ht : Tendsto (fun i => rankCost b (e i) (-log (d i)/(r i:ℝ))) atTop
        (𝓝 (rankCost b 0 0)) := hc.tendsto.comp (h0.prodMk_nhds h)
    filter_upwards [ht.eventually (gt_mem_nhds hzz)] with i hi
    exact lt_of_le_of_lt (rank_window (hr i) (he i) (he1 i) (hd i) (hd1 i) hb) hi

end
end RPC
