module
public import RPC.Ramp
@[expose] public section
namespace RPC.Schedule
open Real Finset
noncomputable section

def Valid (f : ℝ → ℝ) := ∀ e t : ℝ, 2 ≤ e → t-1 ≤ F (e-1) → f t ≤ log e

def Book (a m c : ℝ) (P : ℕ → ℕ → ℝ) := ∃ f : ℝ → ℝ,
    Valid f ∧ (∀ x ≥ c, f x = a+m*x) ∧
      ∀ r k : ℕ, 0 < (r:ℝ) → 3*r ≤ k → P r k ≤ area r k f

lemma first : Book 0.6931 0.25 0 (fun r k => 0.6931*k+0.25*contribution 0 r k) := by
  refine ⟨fun t => 0.6931+0.25*t,fun e t he ht => tangent (y:=1) (by norm_num) he ht
    (by norm_num) (by norm_num;linarith [Real.log_two_gt_d9]),fun _ _ => rfl,?_⟩
  intro r k hr hk
  have h := estimate (c:=0) hr hk le_rfl (by norm_num)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.25))).trans_eq ?_
  unfold area
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm (k:ℝ),← Finset.mul_sum]
  have h0 (i : ℕ) : 0 ≤ ((i:ℝ)+1)/r := by positivity
  simp [ramp,max_eq_right (h0 _)]

lemma Book.next {a a' m m' c c' : ℝ} {P : ℕ → ℕ → ℝ} (h : Book a m c P)
    (hc : c ≤ c') (h0 : 0 ≤ c') (h1 : c' ≤ 3.44) (hm : m ≤ m') (ha : a' = a-(m'-m)*c')
    (hv : Valid (fun t => a'+m'*t)) :
    Book a' m' c' (fun r k => P r k + (m'-m)*contribution c' r k) := by
  obtain ⟨f,hf,he,hp⟩ := h
  let g := fun t => f t+(m'-m)*ramp c' t
  have hg (x : ℝ) (hx : c' ≤ x) : g x = a'+m'*x := by
    unfold g ramp
    rw [max_eq_right (sub_nonneg.mpr hx),he x (hc.trans hx),ha]
    ring
  refine ⟨g,?_,hg,?_⟩
  · intro e t he' ht
    rcases le_total t c' with h|h
    · simpa [g,ramp,max_eq_left (sub_nonpos.mpr h)] using hf e t he' ht
    rw [hg t h]
    exact hv e t he' ht
  intro r k hr hk
  have h2 := estimate hr hk h0 h1
  refine (add_le_add (hp _ _ hr hk) (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hm))).trans_eq ?_
  unfold area g
  rw [sum_add_distrib,← Finset.mul_sum]

lemma log_above {x a : ℝ} (hx : 0 < x) {k : ℕ} (h : x/2^k ≤ exp a) :
    log x ≤ a+k*log 2 := by
  have ht := (log_le_iff_le_exp (by positivity)).mpr h
  rw [log_div hx.ne' (by positivity),log_pow] at ht
  linarith

lemma log_below {x a : ℝ} (hx : 0 < x) {k : ℕ} (h : 2^k/x ≤ exp a) :
    k*log 2-a ≤ log x := by
  have ht := (log_le_iff_le_exp (by positivity)).mpr h
  rw [log_div (by positivity) hx.ne',log_pow] at ht
  linarith
end
end RPC.Schedule
