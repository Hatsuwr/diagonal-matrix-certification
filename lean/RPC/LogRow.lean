module
public import RPC.Tilt
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
@[expose] public section
/-! The signed logarithmic loss. The circular scalar integral is exactly
Euler's constant, with the unnormalized Gaussian density. -/
namespace RPC.Tilt
open Proof Proof.Gaussian Matrix MeasureTheory Real Finset
open scoped ComplexOrder
noncomputable section
variable {n : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
lemma gamma_bound : eulerMascheroniConstant ≤ 29/50 := by
  refine (eulerMascheroniConstant_lt_eulerMascheroniSeq' 256).le.trans ?_
  rw [eulerMascheroniSeq',ite_eq_right (by decide)]
  have hh : (↑(harmonic 256):ℝ) ≤ 61244/10000 := by norm_num
  have hl : log (↑(256:ℕ)) = 8*log 2 := by
    rw [show (↑(256:ℕ):ℝ) = 2^8 by norm_num,Real.log_pow]
    norm_num
  rw [hl]
  linarith! [Real.log_two_gt_d9]

lemma row_ae {v : Fin n → ℂ} (hv : 0 < energy v) :
    ∀ᵐ z : Fin n → ℂ, 0 < ‖v ⬝ᵥ z‖^2 := by
  let f := fun k => rowLoss k v
  have hi (k) : Integrable (f k) := Integrable.of_integral_ne_zero
    ((integral_rowLoss k hv).trans_ne (pow_pos pi_pos _).ne')
  have hn : 0 ≤ᵐ[volume] (fun z => f 1 z-f 0 z) := by
    refine Filter.Eventually.of_forall fun z => sub_nonneg.mpr ?_
    exact mul_le_mul_of_nonneg_right (by unfold loss; split <;> simp) (density_pos z).le
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn ((hi 1).sub (hi 0))).mp (by
    rw [integral_sub (hi 1) (hi 0),show f 1 = rowLoss 1 v from rfl,
      show f 0 = rowLoss 0 v from rfl,integral_rowLoss _ hv,integral_rowLoss _ hv,sub_self])
  filter_upwards [hh] with z hz
  by_contra! h
  have ht : ‖v ⬝ᵥ z‖^2/energy v ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hv.le
  simp [f,rowLoss,loss,ht,(density_pos z).ne'] at hz

def logRow (v z : Fin n → ℂ) :=
  -log (‖v ⬝ᵥ z‖ ^ 2 / energy v) * density z

lemma integral_logRow {v : Fin n → ℂ} (hv : 0 < energy v) :
    (∫ z, logRow v z) = eulerMascheroniConstant * π^n := by
  obtain ⟨U,j,hj⟩ := rotate_row v hv
  have hm : Measurable (logRow v) := by
    unfold logRow
    refine Measurable.mul ?_ density_measurable
    unfold dotProduct
    fun_prop
  have hc := change_variables (U : Matrix (Fin n) (Fin n) ℂ)
    (by rw [unitary_jacobian]; exact zero_lt_one) hm
  rw [unitary_jacobian, inv_one, one_mul] at hc
  rw [← hc]
  have he (z : Fin n → ℂ) : logRow v ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) =
      -log (‖z j‖ ^ 2) * density z := by
    rw [logRow, hj, mul_div_cancel_left₀ _ hv.ne', density, unitary_energy]
    rfl
  simp_rw [he]
  have hp : 0 < eulerMascheroniConstant := lt_trans (by norm_num) one_half_lt_eulerMascheroniConstant
  have hi : (∫ w : ℂ, -log (‖w‖ ^ 2) * exp (-‖w‖ ^ 2)) = π * eulerMascheroniConstant := by
    rw [radial (fun x => -log x * exp (-x)),eulerMascheroniConstant_eq_neg_integral_log]
    simp [neg_mul,integral_neg]
  have hh := integral_one_coordinate j (fun w => eulerMascheroniConstant⁻¹ * -log (‖w‖^2)) (by
    simp_rw [mul_assoc]
    rw [integral_const_mul,hi]
    field_simp)
  simp_rw [mul_assoc] at hh
  rw [integral_const_mul,Fintype.card_fin] at hh
  rw [← hh, mul_inv_cancel_left₀ hp.ne']

end
end RPC.Tilt
