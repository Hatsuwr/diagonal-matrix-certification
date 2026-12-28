module
public import RPC.LocalLaw
public import RPC.Transfer
@[expose] public section
namespace RPC.Ordered
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r m : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
variable {τ M W B : ℝ}

/-- Transfer a conditional estimate back to the actual law at r pivots. -/
theorem transfer (hA : A.PosSemidef) (hr : 2 ≤ r) (hrk : r < A.rank) (hn : r+m ≤ n)
    (hB : 0 < B) (hW : 0 < W)
    (f : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hf : ∀ R, R.PosSemidef → 0 < f R → cutoff r * tailEigenvalueSum A hA.1 r ≤ (trace R).re ∧
      f R ^ 4 ≤ (pathCost (fun _ => 1) m R / W)^3) :
    4 * expectation f r A ≤ cap r/B^3 +
      3*B*((r+m).choose r:ℝ)*(tailEigenvalueSum A hA.1 r)^m/W := by
  let e := esymmEigenvalues A hA.1 r
  let d := fun S => (principal A S).det.re
  let P := pathCost (n:=n) (fun _ => 1) m
  let c := 3*B/(e*W)
  let μ := pivotLaw A
  let ν := volumeLaw A hA.1
  let L := fun S => if 0 < μ S ∧ 0 < f (setResidual A S) then μ S ^ 4 / ν S ^ 3 else 0
  let T := (univ : Finset (Fin n)).powersetCard r
  have he : 0 < e := esymmEigenvalues_pos hA hrk.le
  have hc : 0 ≤ c := by unfold c; positivity
  have hl : ∑ S ∈ T, L S ≤ cap r := by
    have h := law hA hr hrk (T.filter (fun S => 0 < μ S ∧ 0 < f (setResidual A S))) (by
      intro S hS
      obtain ⟨hS,hμ,hf0⟩ := mem_filter.mp hS
      have hs := (mem_powersetCard.mp hS).2
      have hν := volumeLaw_pos_of_pivotLaw_pos hA hs hrk hμ
      exact ⟨hs,hμ,(hf _ (setResidual_posSemidef hA (principal_posDef_of_volumeLaw_pos hA hν)) hf0).1⟩)
    rw [sum_filter] at h
    exact h
  have hterm (S) (hS : S ∈ T) :
      4*(μ S * f (setResidual A S)) ≤
        L S / B^3 + c * (d S * P (setResidual A S)) := by
    have hs := (mem_powersetCard.mp hS).2
    have hν : ν S = d S / e := by unfold ν volumeLaw d e; rw [hs]
    have hd : 0 ≤ d S :=
      (Complex.le_def.mp (show (principal A S).PosSemidef from hA.submatrix _).det_nonneg).1
    have hμ : 0 ≤ μ S := pivotLaw_nonneg hA S
    by_cases hpos : 0 < μ S ∧ 0 < f (setResidual A S)
    case neg =>
      have hl : μ S * f (setResidual A S) ≤ 0 := by
        rcases hμ.eq_or_lt with hh|hh
        · simp [← hh]
        exact mul_nonpos_of_nonneg_of_nonpos hμ (le_of_not_gt fun h => hpos ⟨hh,h⟩)
      simp only [L,ite_eq_right hpos,zero_div,zero_add]
      refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hl) (mul_nonneg hc ?_)
      rcases hd.eq_or_lt with hh|hh
      · simp [← hh]
      have hv : 0 < ν S := hν.symm ▸ div_pos hh he
      exact mul_nonneg hd (cost_nonneg (setResidual_posSemidef hA
        (principal_posDef_of_volumeLaw_pos hA hv)) m)
    have hv : 0 < ν S := volumeLaw_pos_of_pivotLaw_pos hA hs hrk hpos.1
    have hR := setResidual_posSemidef hA (principal_posDef_of_volumeLaw_pos hA hv)
    refine (young_four hμ (mul_pos hB hv)
      (div_nonneg (cost_nonneg hR m) hW.le) (fun h => (hf _ hR h).2)).trans_eq ?_
    unfold L
    rw [ite_eq_left hpos,hν,mul_pow]
    unfold c P
    ring
  have hv := mul_le_mul_of_nonneg_left (volume_bound hA r m hn) hc
  rw [expectation_eq_sum_pivotLaw hA hrk,mul_sum]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib,← sum_div,← Finset.mul_sum]
  refine (add_le_add (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ B^3)) hv).trans_eq ?_
  change cap r/B^3+c*(((r+m).choose r:ℝ)*e*_) = _
  unfold c
  field_simp


def bill (r : ℕ) := exp (2645/1000*(r:ℝ)-92/100)

theorem cap_le (hr : 2 ≤ r) : cap r ≤ (bill r)^3 := by
  unfold cap price bill
  have he : ((4:ℝ)^4)^(r-1) = exp (↑(r-1:ℕ)*(4*log 4)) := by
    rw [exp_natCast_mul,show (4:ℝ)*log 4 = ↑(4:ℕ)*log 4 by norm_num,exp_natCast_mul,exp_log (by norm_num)]
  rw [he,← exp_add,← exp_add,← exp_natCast_mul,exp_le_exp,Nat.cast_sub (by omega : 1 ≤ r)]
  have h4 : log 4 ≤ 13863/10000 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  linarith [mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ r-1 by linarith)]
theorem pay (hA : A.PosSemidef) (hr : 2 ≤ r) (hrk : r < A.rank) (hn : r+m ≤ n)
    (hW : 0 < W) (hw : bill r *
      ((r+m).choose r:ℝ)*(tailEigenvalueSum A hA.1 r)^m ≤ W)
    (f : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hf : ∀ R, R.PosSemidef → 0 < f R → cutoff r * tailEigenvalueSum A hA.1 r ≤ (trace R).re ∧
      f R ^ 4 ≤ (pathCost (fun _ => 1) m R / W)^3) :
    expectation f r A ≤ 1 := by
  let b := bill r
  have hb : 0 < b := by unfold b bill; positivity
  have hu : cap r/b^3 ≤ 1 := (div_le_one (by positivity)).mpr (cap_le hr)
  have hv : 3*b*((r+m).choose r:ℝ)*(tailEigenvalueSum A hA.1 r)^m/W ≤ 3 := by
    rw [div_le_iff₀ hW]
    change b*_ * _ ≤ W at hw
    linarith only [hw]
  linarith only [transfer hA hr hrk hn hb hW f hf,hu,hv]

end
end RPC.Ordered
