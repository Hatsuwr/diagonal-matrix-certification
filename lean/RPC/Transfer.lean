module
public import RPC.Law
public import RPC.Staged
@[expose] public section
namespace RPC
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r m : ℕ} {R A : Matrix (Fin n) (Fin n) ℂ}
variable {τ M W B : ℝ}

lemma young_four {u v f y : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hy : 0 ≤ y) (hf : 0 < f → f^4 ≤ y^3) :
    4*(u*f) ≤ u^4/v^3 + 3*v*y := by
  rcases le_or_gt f 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 4)
      (mul_nonpos_of_nonneg_of_nonpos hu h)).trans (by positivity)
  let a := u^4/v^3
  let b := v*y
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hg : 256*a*b^3 ≤ (a+3*b)^4 := by
    have h' : 0 ≤ (a-b)^2*(a^2+14*a*b+81*b^2) := by positivity
    linarith only [h']
  have hx : (4*(u*f))^4 ≤ (a+3*b)^4 := by
    refine le_trans ?_ hg
    unfold a b
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (hf h) (by positivity : 0 ≤ u^4)]
  by_contra! ht
  exact (not_lt.mpr hx) (pow_lt_pow_left₀ (show a+3*b < 4*(u*f) by unfold a b; linarith)
    (by positivity) (by decide))

lemma cost_nonneg (hR : R.PosSemidef) (m : ℕ) :
    0 ≤ pathCost (fun _ => 1) m R := by
  induction m generalizing R with
  | zero => simp [pathCost]
  | succ m ih =>
    rw [pathCost]
    exact mul_nonneg (re_trace_nonneg hR) (sum_nonneg fun i _ => mul_nonneg
      (div_nonneg (re_diag_nonneg hR i) (re_trace_nonneg hR)) (ih (pivotStep_posSemidef hR i)))

/-- Transfer a conditional estimate back to the actual law at r pivots. -/
theorem transfer (hA : A.PosSemidef) (hr : 1 ≤ r) (hrk : r < A.rank) (hn : r+m ≤ n)
    (hB : 0 < B) (hW : 0 < W)
    (f : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (hf : ∀ R, R.PosSemidef → 0 < f R → f R ^ 4 ≤ (pathCost (fun _ => 1) m R / W^m)^3) :
    4 * expectation f r A ≤ lawCap r/B^3 +
      3*B*((r+m).choose r:ℝ)*(tailEigenvalueSum A hA.1 r)^m/W^m := by
  let e := esymmEigenvalues A hA.1 r
  let d := fun S => (principal A S).det.re
  let P := pathCost (n:=n) (fun _ => 1) m
  let c := 3*B/(e*W^m)
  let μ := pivotLaw A
  let ν := volumeLaw A hA.1
  let L := fun S => if 0 < ν S then μ S ^ 4 / ν S ^ 3 else 0
  let T := (univ : Finset (Fin n)).powersetCard r
  have he : 0 < e := esymmEigenvalues_pos hA hrk.le
  have hc : 0 ≤ c := by unfold c; positivity
  have hl : ∑ S ∈ T, L S ≤ lawCap r := by
    have h := fourth_law hA hr hrk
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
      (div_nonneg (cost_nonneg hR m) (pow_nonneg hW.le _)) (hf _ hR)).trans_eq ?_
    unfold L
    rw [ite_eq_left hv,hν,mul_pow]
    unfold c P
    ring
  have hv := mul_le_mul_of_nonneg_left (volume_bound hA r m hn) hc
  rw [expectation_eq_sum_pivotLaw hA hrk,mul_sum]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib,← sum_div,← Finset.mul_sum]
  refine (add_le_add (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ B^3)) hv).trans_eq ?_
  change lawCap r/B^3+c*(((r+m).choose r:ℝ)*e*_) = _
  unfold c
  field_simp

end
end RPC
