module
public import RPC.Tangent
@[expose] public section
namespace RPC.Block
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {τ e v a : ℝ} {f g : ℝ → ℝ}

theorem Lower.last {j : ℕ} (hj : 7*r ≤ 8*(j+1)) (h : Lower A k f g) (hA : A.PosSemidef) (hr : 1 ≤ r)
    (ht : 0 < τ) (heq : tailEigenvalueSum A hA.1 r = τ)
    (he : 1 < e) (ha : a = 2*e/(e+1)*τ) (hv : 1 ≤ v)
    (hsmall : v ≤ exp ((1-1/e^2)*(7/16))) :
    ∃ u, Lower A (j+k) u (group a v j f g) := by
  let c := exp (log v / (↑(j+1:ℕ):ℝ))
  have hj' : 0 < (↑(j+1:ℕ):ℝ) := by positivity
  have hv' : 0 < v := by linarith
  have hc : 1 ≤ c := one_le_exp_iff.mpr (div_nonneg (log_nonneg hv) hj'.le)
  have hcv : c^(j+1) = v := by
    unfold c
    rw [← exp_natCast_mul,mul_div_cancel₀ _ hj'.ne',exp_log hv']
  have hco : c^2*(1-(1-1/e^2)/r) ≤ 1 := by
    have hh : 1-(1-1/e^2)/r ≤ exp (-(log v/↑(j+1:ℕ)+log v/↑(j+1:ℕ))) := by
      refine le_trans ?_ (add_one_le_exp _)
      have hx := (log_le_iff_le_exp hv').mpr hsmall
      have hfit : 7*(r:ℝ) ≤ 8*↑(j+1:ℕ) := by exact_mod_cast hj
      have hpos : 0 ≤ 1-1/e^2 := by
        rw [sub_nonneg,div_le_one (by positivity)]
        nlinarith
      have hv0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hb : (log v+log v)/↑(j+1:ℕ) ≤ (1-1/e^2)/r := by
        rw [div_le_div_iff₀ hj' hv0]
        linarith only [mul_le_mul_of_nonneg_right hx hv0.le,mul_le_mul_of_nonneg_left hfit hpos]
      rw [add_div] at hb
      linarith only [hb]
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg c)).trans_eq ?_
    unfold c
    rw [sq,← exp_add,← exp_add,add_neg_cancel,exp_zero]
  have hp : 0 < e := by linarith
  have H := h.stretch (show 0 ≤ a by rw [ha]; positivity) hc
    (tangent_step hA hr ht heq he ha hc hco) j 1 le_rfl
  rw [hcv] at H
  exact ⟨_,H⟩


end
end RPC.Block
