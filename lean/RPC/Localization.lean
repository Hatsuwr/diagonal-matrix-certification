module
public import RPC.LocalPay
public import RPC.Schedule
@[expose] public section
/-! Positivity of the supporting line forces a large initial trace. -/
namespace RPC.Schedule
open Proof Matrix Real Ordered
open scoped ComplexOrder
noncomputable section
variable {n r k : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {τ D : ℝ}

lemma log_twelve : log 12 ≤ 2.486 := by
  have ht : (3/2:ℝ) ≤ exp 0.406 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [show (12:ℝ) = 2^3*(3/2) by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
  push_cast
  linarith [log_two_lt_d9,(log_le_iff_le_exp (by norm_num)).mpr ht]

lemma bound_log {v : ℝ} (hv : 0 < v) (hu : v ≤ 12) :
    F v ≤ 2.486-2*(12-v)/(12+v)-1/v := by
  have h := le_log_one_add_of_nonneg (show 0 ≤ (12-v)/v from div_nonneg (by linarith) hv.le)
  rw [show 1+(12-v)/v=12/v by field_simp;ring,log_div (by norm_num) hv.ne',
    show 2*((12-v)/v)/((12-v)/v+2)=2*(12-v)/(12+v) by field_simp;ring] at h
  unfold F
  linarith [log_twelve]

set_option maxHeartbeats 700000 in
lemma finite_gap {x : ℝ} (hr : (2:ℝ) ≤ x) :
    2.486-2*(12-(12*x-8)/(x+8))/(12+(12*x-8)/(x+8))-1/((12*x-8)/(x+8)) ≤
      3.44-1/x+(1-2/(1-8/(9*x))) := by
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hr
  rw [show 12*(2+a)-8=16+12*a by ring,show 1-8/(9*(2+a))=(10+9*a)/(9*(2+a)) by field_simp;ring]
  field_simp
  ring_nf
  linarith [show 0 ≤ a^3 by positivity,show 0 ≤ a^4 by positivity,sq_nonneg a]

lemma level (hr : 2 ≤ r) (hk : 86*r ≤ 25*k+25) :
    0 < cutoff r-1 ∧ F (cutoff r-1) ≤ (k:ℝ)/r + F (1-8/(9*r)) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have hk' : 86*(r:ℝ) ≤ 25*k+25 := by exact_mod_cast hk
  have ht : 3.44-1/(r:ℝ) ≤ k/r := by field_simp;linarith
  have hy : 0 < 1-8/(9*(r:ℝ)) := by field_simp;linarith
  have hv : 0 < (12*(r:ℝ)-8)/(r+8) := by field_simp;linarith
  rw [show cutoff r-1=(12*(r:ℝ)-8)/(r+8) by unfold cutoff;field_simp;ring]
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [log_inv,← one_div] at hh
  refine ⟨hv,(bound_log hv (by field_simp;linarith)).trans ((finite_gap hr').trans ?_)⟩
  unfold F
  rw [show 2/(1-8/(9*(r:ℝ))) = 1/(1-8/(9*(r:ℝ)))+1/(1-8/(9*(r:ℝ))) by ring]
  linarith

lemma step (hA : A.PosSemidef) (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hr : 1 ≤ r) (ht : 0 < τ) (heq : tailEigenvalueSum A hA.1 r = τ)
    (m : ℕ) (hm : τ < expectedResidualTrace m R) :
    expectedResidualTrace (m+1) R ≤ expectedResidualTrace m R -
      (expectedResidualTrace m R-τ)^2/(r*expectedResidualTrace m R) := by
  let x := expectedResidualTrace m R
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r from hr)
  let b : ℝ := 1 - (1 - τ ^ 2 / x ^ 2) / r
  let a : ℝ := x - (x - τ) ^ 2 / (r * x) - b * x
  have h1 : expectedResidualTrace (m+1) R =
      expectation (fun R => expectedResidualTrace 1 R) m R := by
    rw [expectedResidualTrace_eq_expectation, expectation_succ_eq]
    congr 1
    funext R
    exact (expectedResidualTrace_eq_expectation 1 R).symm
  have h2 : expectation (fun R => expectedResidualTrace 1 R) m R ≤
      expectation (fun R => a + b * (trace R).re) m R := by
    refine expectation_mono hR (fun Y hY hRY => ?_) _
    have hh : (A-Y).PosSemidef := by rw [show A-Y=(A-R)+(R-Y) by abel];exact hAR.add hRY
    have h := expectedResidualTrace_one_le hA hY hh hr
    rw [heq] at h
    refine h.trans ?_
    refine (drift_tangent ht hm hr0).trans_eq ?_
    change x - (x-τ)^2/(r*x) + b * ((trace Y).re-x) = a + b * (trace Y).re
    unfold a
    ring
  rw [expectation_affine_trace a b m R hR] at h2
  rw [h1]
  refine h2.trans_eq ?_
  change a + b*x = x-(x-τ)^2/(r*x)
  unfold a
  ring


theorem localize (hA : A.PosSemidef) (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hr : 2 ≤ r) (ht : 0 < τ) (heq : tailEigenvalueSum A hA.1 r = τ)
    (hk : 86*r ≤ 25*k+25) (hd : 9*(r:ℝ)/8 ≤ D)
    (hf : 0 < 1+D*(expectedResidualTrace k R/τ-2)) :
    cutoff r*τ ≤ (trace R).re := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have hd0 : 0 < D := by linarith
  have hy : 0 < 1-8/(9*(r:ℝ)) := by field_simp;linarith
  have he : 1-8/(9*(r:ℝ)) < (expectedResidualTrace k R-τ)/τ := by
    have hh : 1/D ≤ 8/(9*(r:ℝ)) := by field_simp;linarith
    have hb : 2-expectedResidualTrace k R/τ < 1/D := by rw [lt_div_iff₀ hd0];linarith
    rw [sub_div,div_self ht.ne']
    linarith
  have hf' := F_strict hy he
  have hm : τ < expectedResidualTrace k R := by linarith [(lt_div_iff₀ ht).mp (hy.trans he)]
  have hu := clock ht hr0 (fun j => expectedResidualTrace j R) (step hA hR hAR (by omega) ht heq)
    (fun j => expectedResidualTrace_antitone hR (by omega)) k hm
  obtain ⟨hb,hh⟩ := level hr hk
  have h0 := hm.trans_le (expectedResidualTrace_antitone hR (Nat.zero_le k))
  rw [expectedResidualTrace.eq_1] at h0
  change (k:ℝ)/r ≤ F (((trace R).re-τ)/τ) - _ at hu
  by_contra! h
  have hj : ((trace R).re-τ)/τ < cutoff r-1 := by rw [div_lt_iff₀ ht];linarith
  linarith [F_strict (div_pos (sub_pos.mpr h0) ht) hj]
end
end RPC.Schedule
