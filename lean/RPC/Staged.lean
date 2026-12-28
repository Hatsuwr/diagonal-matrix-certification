module
public import RPC.Speed
public import RPC.Risk
@[expose] public section
/-! A flexible two-phase sufficient count. Both phases refer to the same run. -/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
variable {τ ε c M δ q : ℝ} {G : ℝ → ℝ}

lemma risk_range (hR : R.PosSemidef) (ε τ : ℝ) (k : ℕ) :
    0 ≤ expectation (failure ε τ) k R ∧ expectation (failure ε τ) k R ≤ 1 := by
  have h0 := expectation_affine_trace 0 0 k R hR
  have h1 := expectation_affine_trace 1 0 k R hR
  simp only [zero_mul,add_zero] at h0 h1
  constructor
  · rw [← h0]
    exact expectation_mono hR (fun X _ _ => by rw [failure]; split <;> norm_num) _
  rw [← h1]
  exact expectation_mono hR (fun X _ _ => by rw [failure]; split <;> norm_num) _

lemma split_risk (hc : Rate r ε c G) (hr : 1 ≤ r) (ht : 0 < τ) (he : 0 < ε)
    (hR : R.PosSemidef) (htail : tailEigenvalueSum R hR.1 r ≤ τ)
    (M : ℝ) (k m : ℕ) :
    expectation (failure ε τ) (k+m) R ≤
      exp (G M-G ε-m*c) + expectation (failure M τ) k R := by
  rw [expectation_add]
  let L := exp (G M-G ε-m*c)
  have h' := expectation_affine (failure M τ) L 1 k hR
  rw [one_mul] at h'
  rw [← h']
  refine expectation_mono hR (fun X hX hRX => ?_) _
  rw [one_mul,failure]
  split
  · exact (risk_range hX ε τ m).2.trans (le_add_of_nonneg_left (exp_pos _).le)
  next h =>
    rw [add_zero]
    exact local_risk hc hr ht he hX ((tailEigenvalueSum_mono hR hX hRX r).trans htail)
      (not_lt.mp h) m

def warm (r : ℕ) (M τ : ℝ) (R : Matrix (Fin n) (Fin n) ℂ) :=
  if (1+M)*τ < (trace R).re then potential (r/τ) R else 0

lemma warm_step (hR : R.PosSemidef) (hr : 1 ≤ r) (ht : 0 < τ) (hM : 0 < M)
    (htail : tailEigenvalueSum R hR.1 r ≤ τ) :
    expectation (warm r M τ) 1 R ≤ exp (-log ((1+M)/2))*warm r M τ R := by
  by_cases h : (1+M)*τ < (trace R).re
  case neg =>
    have hzero : ∀ X : Matrix (Fin n) (Fin n) ℂ, (R-X).PosSemidef → warm r M τ X = 0 := by
      intro X hX
      have hh := re_trace_nonneg hX
      rw [trace_sub,Complex.sub_re] at hh
      rw [warm,ite_eq_right (by linarith)]
    rw [hzero R (by simpa using PosSemidef.zero),mul_zero]
    suffices expectation (warm r M τ) 1 R ≤ expectation (fun _ => 0) 1 R by
      simpa [expectation] using this
    exact expectation_mono hR (fun X _ hX => (hzero X hX).le) 1
  have hT := lt_trans (by positivity : 0 < (1+M)*τ) h
  have hn : R ≠ 0 := by intro hn; simp [hn] at hT
  have hd : (trace (damped (r/τ) R)).re ≤ (1+M)⁻¹*2*(trace R).re := by
    refine (trace_damped_le_two hR hr ht htail).trans ?_
    field_simp
    linarith
  have hle : expectation (warm r M τ) 1 R ≤ expectation (potential (r/τ)) 1 R := by
    refine expectation_mono hR (fun X hX _ => ?_) _
    rw [warm]
    split
    · exact le_rfl
    exact (potential_pos hX (by positivity)).le
  refine hle.trans ?_
  rw [expectation_potential_one hR (by positivity) hn, warm,ite_eq_left h,exp_neg,
    exp_log (by positivity),div_le_iff₀ hT]
  exact (mul_le_mul_of_nonneg_left hd (potential_pos hR (by positivity : 0 ≤ (r:ℝ)/τ)).le).trans_eq
    (by field_simp)

lemma warm_risk (hA : A.PosSemidef) (hr : 1 ≤ r) (hrk : r < A.rank)
    (hM : 0 < M) (j : ℕ) :
    expectation (failure M (tailEigenvalueSum A hA.1 r)) (2*r+j) A ≤
      exp (8*r-j*log ((1+M)/2)) := by
  let τ := tailEigenvalueSum A hA.1 r
  have ht : 0 < τ := tailEigenvalueSum_pos hA hrk
  let P := potential (n:=n) (r/τ)
  let a := exp (-(j*log ((1+M)/2)))
  rw [expectation_add]
  calc
    _ ≤ expectation (fun X => a*P X) (2*r) A := by
      refine expectation_mono hA (fun X hX hAX => ?_) _
      have hf : expectation (failure M τ) j X ≤ expectation (warm r M τ) j X := by
        refine expectation_mono hX (fun Y hY _ => ?_) _
        rw [failure,warm]
        split
        · exact one_le_potential hY (by positivity)
        exact le_rfl
      refine hf.trans ((geometric_block (warm r M τ) hX (fun Y hY hXY =>
        warm_step hY hr ht hM ((tailEigenvalueSum_mono hX hY hXY r).trans
          (tailEigenvalueSum_mono hA hX hAX r))) j).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [warm]
      split
      · exact le_rfl
      exact (potential_pos hX (by positivity : 0 ≤ (r:ℝ)/τ)).le
    _ ≤ a*exp (8*r) := by
      rw [expectation_scale P _ _ hA]
      exact mul_le_mul_of_nonneg_left (expectation_potential_le hA hr hrk) (exp_pos _).le
    _ = _ := by unfold a; rw [← exp_add]; congr 1; ring

def steps (d L c : ℝ) : ℕ := ⌈(d+L)/c⌉₊

lemma steps_le {d : ℝ} (hc : 0 < c) (hd : 0 < δ) :
    exp (d-steps d (log (2/δ)) c*c) ≤ δ/2 := by
  have hs : (d+log (2/δ))/c ≤ (steps d (log (2/δ)) c:ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hc] at hs
  rw [← le_log_iff_exp_le (by positivity),← inv_div (2:ℝ) δ,log_inv]
  linarith

theorem staged (hA : A.PosSemidef) (hr : 1 ≤ r) (he : 0 < ε)
    (hc : Rate r ε c G) (hc' : 0 < c) (hd : 0 < δ) (hM : 1 < M) :
    expectation (failure ε (tailEigenvalueSum A hA.1 r))
      (min n (2*r + steps (8*r) (log (2/δ)) (log ((1+M)/2)) +
        steps (G M-G ε) (log (2/δ)) c)) A ≤ δ := by
  let j := steps (8*r) (log (2/δ)) (log ((1+M)/2))
  let m := steps (G M-G ε) (log (2/δ)) c
  have hn := Matrix.rank_le_width A
  by_cases hx : A.rank ≤ min n (2*r+j+m)
  · rw [failure_exhausted hA hx (mul_nonneg (by positivity) (tailEigenvalueSum_nonneg hA r))]
    exact hd.le
  have hrk : r < A.rank := by omega
  rw [min_eq_right (by change 2*r+j+m ≤ n; omega)]
  refine (split_risk hc hr (tailEigenvalueSum_pos hA hrk) he hA le_rfl M (2*r+j) m).trans ?_
  refine (add_le_add (steps_le hc' hd) ((warm_risk hA hr hrk (by linarith : 0 < M) j).trans
    (steps_le (log_pos (by linarith)) hd))).trans_eq ?_
  ring

theorem speed_run (hA : A.PosSemidef) (hr : 1 ≤ r) (hq : 0 < q) (he : q < ε)
    (hd : 0 < δ) (hM : 1 < M) :
    expectation (failure ε (tailEigenvalueSum A hA.1 r))
      (min n (2*r + steps (8*r) (log (2/δ)) (log ((1+M)/2)) +
        steps (speed r q M-speed r q ε) (log (2/δ)) (log (1+q)))) A ≤ δ :=
  staged hA hr (hq.trans he) (speed_rate hr hq he) (log_pos (by linarith)) hd hM

end
end RPC
