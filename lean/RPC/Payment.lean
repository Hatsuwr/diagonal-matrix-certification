module
public import RPC.Four
@[expose] public section
namespace RPC.Block
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r j : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {τ : ℝ}

lemma weight_pos (r j : ℕ) (ht : 0 < τ) : 0 < weight r j τ := by
  unfold weight four q₁ q₂ q₃ q₄
  positivity

lemma slope_pos (hr : 1 ≤ r) (j : ℕ) : 0 < slope r j := by
  have hr' : 0 < r := hr
  unfold slope d₁ d₂ d₃ d₄
  positivity

set_option maxHeartbeats 800000 in
theorem buy (hr : 1 ≤ r) (hj : j < r) (hj' : 7*r ≤ 8*j+7) (ht : 0 < τ) :
    (409/10:ℝ)^r/(18/5)*((r+(3*r+j)).choose r:ℝ)*τ^(3*r+j) ≤ weight r j τ := by
  have h := price (P:=q₁*q₂*q₃) (q:=q₄) hr hj hj' (by norm_num [q₁,q₂,q₃])
    (by norm_num [q₄]) (by norm_num [q₄]) (by norm_num [q₁,q₂,q₃,q₄])
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ τ^(3*r+j))).trans_eq ?_
  unfold weight four
  rw [pow_add,mul_comm 3 r,pow_mul]
  simp only [mul_pow]
  ring

set_option maxHeartbeats 1000000 in
theorem use_paths (hA : A.PosSemidef) (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hr : 1 ≤ r) (ht : 0 < τ) (heq : tailEigenvalueSum A hA.1 r = τ)
    (hj : 7*r ≤ 8*(j+1)) {x : ℝ} (hx : x = expectedResidualTrace (3*r+j) R)
    (hf : 0 < 1+slope r j*(x/τ-2)) :
    (1+slope r j*(x/τ-2))^4 ≤ (pathCost (fun _ => 1) (3*r+j) R / weight r j τ)^3 := by
  have hw := weight_pos r j ht
  have hp := four_paths hA hR hAR hr ht heq hj
  rw [← hx] at hp
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hj' : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hD : d₄ ≤ slope r j := by
    unfold slope
    norm_num [d₁,d₂,d₃,d₄]
    linarith only [hr',hj']
  have hb : (1+slope r j*(x/τ-2))^4 * (weight r j τ)^3 ≤ (lowerProd r j τ x)^3 := by
    refine support ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (slope_pos hr j) rfl hf
    · unfold q₁; positivity
    · unfold q₂; positivity
    · unfold q₃; positivity
    · unfold q₄; positivity
    all_goals
      constructor
      · norm_num [d₁,d₂,d₃,d₄]
      · exact le_trans (by norm_num [d₁,d₂,d₃,d₄]) hD
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact hb.trans (pow_le_pow_left₀ (by unfold lowerProd four factor; positivity) hp 3)
end
end RPC.Block
