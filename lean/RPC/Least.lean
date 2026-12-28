module
public import RPC.RiskFloor
@[expose] public section
/-! Bounds on the least integer working in every dimension. -/
namespace RPC
open Proof Matrix Real Filter Topology
open scoped ComplexOrder
noncomputable section
variable {n r k : ℕ} {ε δ b q M θ c : ℝ} {G : ℝ → ℝ}

def leastCount (r : ℕ) (ε δ : ℝ) := sInf {k : ℕ | Guarantees r k ε δ}

lemma uncap (he : 0 < ε) (hd : 0 < δ)
    (hh : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef),
      expectation (failure ε (tailEigenvalueSum A hA.1 r)) (min n k) A ≤ δ) :
    Guarantees r k ε δ := by
  intro n A hA _
  by_cases h : n ≤ k
  · rw [failure_exhausted hA ((Matrix.rank_le_width A).trans h)
      (mul_nonneg (by positivity) (tailEigenvalueSum_nonneg hA r))]
    exact hd.le
  simpa [min_eq_right (le_of_not_ge h)] using hh A hA

theorem least_works (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) :
    Guarantees r (leastCount r ε δ) ε δ := by
  have hw : Guarantees r (2*r+⌈9*(10*(r:ℝ)-log δ)/ε⌉₊) ε δ :=
    uncap he hd (fun _ hA => single_run hA hr he he1 hd)
  intro n A hA hn
  exact (Nat.sInf_mem (s:={k : ℕ | Guarantees r k ε δ}) ⟨_,hw⟩) A hA hn

lemma least_rate (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hM : 1 < M) (hc : 0 < c) (hG : Rate r ε c G) :
    (leastCount r ε δ : ℝ) ≤ 2*r+2+(8*r+log (2/δ))/log ((1+M)/2)+
      (G M-G ε+log (2/δ))/c := by
  let j := steps (8*r) (log (2/δ)) (log ((1+M)/2))
  let l := steps (G M-G ε) (log (2/δ)) c
  have hw : Guarantees r (2*r+j+l) ε δ :=
    uncap he hd (fun _ hA => staged hA hr he hG hc hd hM)
  have hN : leastCount r ε δ ≤ 2*r+j+l :=
    Nat.sInf_le (s:={k : ℕ | Guarantees r k ε δ}) hw
  have hL : 0 < log (2/δ) := log_pos (by rw [lt_div_iff₀ hd]; linarith)
  have hm : 0 < log ((1+M)/2) := log_pos (by linarith)
  have hg : 0 ≤ G M-G ε := sub_nonneg.mpr (hG.mono le_rfl (he1.trans hM.le))
  have hj : (j:ℝ) ≤ (8*r+log (2/δ))/log ((1+M)/2)+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hl : (l:ℝ) ≤ (G M-G ε+log (2/δ))/c+1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hn' : (leastCount r ε δ:ℝ) ≤ (↑(2*r+j+l):ℝ) := by exact_mod_cast hN
  push_cast at hn'
  linarith

lemma log_fraction (he : 0 < ε) (hθ : 0 < θ) (hθ' : θ < 1) :
    θ*log (1+ε) ≤ log (1+θ*ε) := by
  have hh := convexOn_exp.2 (Set.mem_univ (log (1+ε))) (Set.mem_univ (0:ℝ))
    hθ.le (sub_nonneg.mpr hθ'.le) (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,exp_log (by positivity : 0 < 1+ε)] at hh
  exact (le_log_iff_exp_le (by positivity)).mpr (by linarith)

lemma speed_gap (r : ℕ) (he : 0 < ε) (he1 : ε ≤ 1) (hM : 1 < M)
    (hθ : 0 < θ) (hθ' : θ < 1) :
    speed r (θ*ε) M-speed r (θ*ε) ε ≤ r*((M+1)/(1-θ)) := by
  let q := θ*ε
  have hq : 0 < q := mul_pos hθ he
  have hq' : q < ε := by unfold q; nlinarith
  have ha := sub_pos.mpr hq'
  have hm : 0 < M := by linarith
  have hb := sub_pos.mpr (hq'.trans_le (he1.trans hM.le))
  have hθ0 := sub_pos.mpr hθ'
  have h1 := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h1
  have h2 := log_le_sub_one_of_pos (div_pos he ha)
  rw [log_div he.ne' ha.ne'] at h2
  have h3 := log_le_sub_one_of_pos (div_pos hb hm)
  have h4 : (M-q)/M ≤ 1 := (div_le_one hm).mpr (by linarith)
  have h5 : q*((M-q)/(ε-q)) ≤ M/(1-θ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ ha hθ0]
    rw [show ε-q=ε*(1-θ) by unfold q; ring]
    rw [← mul_assoc M]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hq'.le hm.le]) hθ0.le
  have h6 : ε/(ε-q)=1/(1-θ) := by
    rw [show ε-q=ε*(1-θ) by unfold q; ring]
    field_simp
  change speed r q M-speed r q ε ≤ _
  rw [speed,speed,← mul_sub,log_div ha.ne' he.ne',add_div M 1]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left h1 hq.le,h2,h3,h4,h5,h6,hq]

end
end RPC
