module
public import RPC.BetterLaw
public import RPC.Transfer
@[expose] public section
namespace RPC.Charge
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r m : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
variable {τ M W B : ℝ}

/-- Transfer a conditional estimate back to the actual law at r pivots. -/
theorem transfer (hA : A.PosSemidef) (hr : 1 ≤ r) (hrk : r < A.rank) (hn : r+m ≤ n)
    (hB : 0 < B) (hW : 0 < W)
    (f : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hf : ∀ R, R.PosSemidef → 0 < f R → f R ^ 4 ≤ (pathCost (fun _ => 1) m R / W)^3) :
    4 * expectation f r A ≤ cap r/B^3 +
      3*B*((r+m).choose r:ℝ)*(tailEigenvalueSum A hA.1 r)^m/W := by
  let e := esymmEigenvalues A hA.1 r
  let d := fun S => (principal A S).det.re
  let P := pathCost (n:=n) (fun _ => 1) m
  let c := 3*B/(e*W)
  let μ := pivotLaw A
  let ν := volumeLaw A hA.1
  let L := fun S => if 0 < ν S then μ S ^ 4 / ν S ^ 3 else 0
  let T := (univ : Finset (Fin n)).powersetCard r
  have he : 0 < e := esymmEigenvalues_pos hA hrk.le
  have hc : 0 ≤ c := by unfold c; positivity
  have hl : ∑ S ∈ T, L S ≤ cap r := by
    have h := law hA hr hrk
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
    by_cases hv : 0 < ν S
    case neg =>
      have hz : μ S = 0 := le_antisymm
        (not_lt.mp fun h => hv (volumeLaw_pos_of_pivotLaw_pos hA hs hrk h)) hμ
      have hd0 : d S = 0 := le_antisymm
        (not_lt.mp fun h => hv (hν.symm ▸ div_pos h he)) hd
      simp [hz,hd0,L,hv]
    have hR := setResidual_posSemidef hA (principal_posDef_of_volumeLaw_pos hA hv)
    refine (young_four hμ (mul_pos hB hv)
      (div_nonneg (cost_nonneg hR m) hW.le) (hf _ hR)).trans_eq ?_
    unfold L
    rw [ite_eq_left hv,hν,mul_pow]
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

theorem cap_le (hr : 1 ≤ r) : cap r ≤ (((409:ℝ)/10)^r/(18/5))^3 := by
  have h1 : exp 1 ≤ (2.72:ℝ) := by linarith [exp_one_lt_d9]
  have hh : exp (1/2) ≤ (1.65:ℝ) := by
    have he : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
    nlinarith [exp_pos (1/2)]
  have he : exp (((r:ℝ)+1)/2) = exp (1/2)^r * exp (1/2) := by
    rw [← exp_natCast_mul,← exp_add]; congr 1; ring
  have he2 : exp 2 = exp 1 ^ 2 := by rw [sq,← exp_add]; norm_num
  have h4 : ((4:ℝ)^4)^(r-1) = ((4:ℝ)^4)^r/256 := by
    rw [eq_div_iff (by norm_num)]
    rw [show (256:ℝ)=4^4 by norm_num,← pow_succ,Nat.sub_add_cancel hr]
  unfold cap
  rw [he,he2,h4]
  calc
    _ ≤ ((4:ℝ)^4)^r/256 * (1.65^r * 1.65)^3 * (8*2.72^2)^r := by gcongr
    _ = (4^4*1.65^3*(8*2.72^2))^r * (1.65^3/256) := by
      rw [mul_pow (1.65^r),← pow_mul (1.65:ℝ),mul_comm r 3,pow_mul]
      simp only [mul_pow]
      ring
    _ ≤ (((409:ℝ)/10)^3)^r * ((1/(18/5))^3) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) r)
        (by norm_num) (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul,mul_comm 3 r,pow_mul,← mul_pow,← mul_div_assoc,mul_one]

theorem pay (hA : A.PosSemidef) (hr : 1 ≤ r) (hrk : r < A.rank) (hn : r+m ≤ n)
    (hW : 0 < W) (hw : ((409:ℝ)/10)^r/(18/5) *
      ((r+m).choose r:ℝ)*(tailEigenvalueSum A hA.1 r)^m ≤ W)
    (f : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hf : ∀ R, R.PosSemidef → 0 < f R → f R ^ 4 ≤ (pathCost (fun _ => 1) m R / W)^3) :
    expectation f r A ≤ 1 := by
  let b := ((409:ℝ)/10)^r/(18/5)
  have hb : 0 < b := by unfold b; positivity
  have hu : cap r/b^3 ≤ 1 := (div_le_one (by positivity)).mpr (cap_le hr)
  have hv : 3*b*((r+m).choose r:ℝ)*(tailEigenvalueSum A hA.1 r)^m/W ≤ 3 := by
    rw [div_le_iff₀ hW]
    change b*_ * _ ≤ W at hw
    linarith only [hw]
  linarith only [transfer hA hr hrk hn hb hW f hf,hu,hv]

end
end RPC.Charge
