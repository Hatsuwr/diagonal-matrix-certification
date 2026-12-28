module
public import RPC.Transfer
public import RPC.Moments
@[expose] public section
/-! The same comparison gives both a mean guarantee and a start for the tail guarantee. -/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n r j m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
variable {ε M ρ δ q : ℝ}

def costOK (r j : ℕ) (M ρ : ℝ) :=
  lawCap r * ((r+j).choose r:ℝ)^3 ≤ ρ^4 * ((1+M)^j)^3

lemma initial (hA : A.PosSemidef) (hr : 1 ≤ r) (hrk : r < A.rank) (hn : r+j ≤ n)
    (hM : 0 < M) (hp : 0 < ρ) (hc : costOK r j M ρ)
    (f : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hf : ∀ R, R.PosSemidef → 0 < f R → f R ^ 4 ≤
      (pathCost (fun _ => 1) j R / ((1+M)*tailEigenvalueSum A hA.1 r)^j)^3) :
    expectation f r A ≤ ρ := by
  let τ := tailEigenvalueSum A hA.1 r
  let b := ((r+j).choose r:ℝ)
  let B := ρ*(1+M)^j/b
  have hb : 0 < b := by unfold b; exact_mod_cast Nat.choose_pos (by omega : r ≤ r+j)
  have hB : 0 < B := by unfold B; positivity
  have ht : 0 < τ := tailEigenvalueSum_pos hA hrk
  have hW : 0 < (1+M)*τ := by positivity
  have h1 : lawCap r / B^3 ≤ ρ := by
    change lawCap r * b^3 ≤ ρ^4 * ((1+M)^j)^3 at hc
    unfold B
    rw [div_pow,mul_pow,div_div_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have h2 : 3*B*b*τ^j/((1+M)*τ)^j = 3*ρ := by
    rw [mul_pow]
    unfold B
    field_simp
  have h := transfer hA hr hrk hn hB hW f hf
  rw [h2] at h
  linarith

theorem mean_budget (hA : A.PosSemidef) (hr : 1 ≤ r) (hj : 2 ≤ j)
    (hM : 0 < M) (hc : costOK r j M 1) :
    expectedResidualTrace (r+j) A ≤ (1+M)*tailEigenvalueSum A hA.1 r := by
  by_cases hx : A.rank ≤ r+j
  · rw [expectedResidualTrace_eq_zero_of_rank_le hA hx]
    exact mul_nonneg (by positivity) (tailEigenvalueSum_nonneg hA r)
  have hn := Matrix.rank_le_width A
  have hrk : r < A.rank := by omega
  let W := (1+M)*tailEigenvalueSum A hA.1 r
  have hW : 0 < W := mul_pos (by positivity) (tailEigenvalueSum_pos hA hrk)
  let a := 3*(j:ℝ)/4
  have ha : 0 < a := by unfold a; have : 0 < j := (by omega); positivity
  let f := fun X : Matrix (Fin n) (Fin n) ℂ => 1-a+(a/W)*expectedResidualTrace j X
  have h := initial hA hr hrk (by omega : r+j ≤ n) hM one_pos hc f
    (fun _ hR hp => affine_moment hR hj hW hp)
  unfold f at h
  rw [expectation_affine (expectedResidualTrace j) _ _ _ hA] at h
  have he : expectation (expectedResidualTrace j) r A = expectedResidualTrace (r+j) A := by
    rw [expectedResidualTrace_eq_expectation,expectation_add]
    congr 2
    funext X
    exact expectedResidualTrace_eq_expectation j X
  rw [he] at h
  apply le_of_mul_le_mul_left _ (div_pos ha hW)
  change a/W * _ ≤ a/W * W
  rw [div_mul_cancel₀ _ hW.ne']
  linarith

theorem risk_budget (hA : A.PosSemidef) (hr : 1 ≤ r) (hrk : r < A.rank) (hn : r+j ≤ n)
    (hM : 0 < M) (hp : 0 < ρ) (hc : costOK r j M ρ) :
    expectation (failure M (tailEigenvalueSum A hA.1 r)) (r+j) A ≤ ρ := by
  rw [expectation_add]
  exact initial hA hr hrk hn hM hp hc _ (fun _ hR _ => prob_moment hR
    (mul_pos (by positivity) (tailEigenvalueSum_pos hA hrk)) j)

/-- Single run, two independent scalar cost tests, no restart. -/
theorem sharp_run (hA : A.PosSemidef) (hr : 1 ≤ r) (hq : 0 < q) (he : q < ε)
    (hM : 0 < M) (hp : 0 < ρ) (hd : ρ < δ)
    (hc : costOK r j M ρ) (hm : speed r q M-speed r q ε-log (δ-ρ) ≤ m*log (1+q)) :
    expectation (failure ε (tailEigenvalueSum A hA.1 r)) (min n (r+j+m)) A ≤ δ := by
  have hn := Matrix.rank_le_width A
  have he' := hq.trans he
  by_cases hx : A.rank ≤ min n (r+j+m)
  · rw [failure_exhausted hA hx (mul_nonneg (by positivity) (tailEigenvalueSum_nonneg hA r))]
    exact (hp.trans hd).le
  have hrk : r < A.rank := by omega
  rw [min_eq_right (by omega : r+j+m ≤ n)]
  have h2 : exp (speed r q M-speed r q ε-m*log (1+q)) ≤ δ-ρ := by
    rw [← le_log_iff_exp_le (sub_pos.mpr hd)]
    linarith
  refine (split_risk (speed_rate hr hq he) hr (tailEigenvalueSum_pos hA hrk)
    he' hA le_rfl M (r+j) m).trans ?_
  exact (add_le_add h2 (risk_budget hA hr hrk (by omega) hM hp hc)).trans_eq (by ring)

end
end RPC
