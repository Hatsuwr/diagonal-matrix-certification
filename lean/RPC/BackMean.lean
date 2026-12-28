module
public import RPC.Backward
public import RPC.Budgets
@[expose] public section
namespace RPC
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r j : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {M τ W : ℝ}

def back (r j : ℕ) (τ x : ℝ) : ℝ :=
  3*τ/2 + exp (4/(9*(r:ℝ)))^j * (x-3*τ/2)

lemma back_affine (hA : A.PosSemidef) (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hr : 1 ≤ r) (ht : 0 < τ) (he : tailEigenvalueSum A hA.1 r = τ)
    (hj : 2 ≤ j) (hW : 0 < W)
    (hp : 0 < 1-3*(j:ℝ)/4+(3*(j:ℝ)/4/W)*back r j τ (expectedResidualTrace j R)) :
    (1-3*(j:ℝ)/4+(3*(j:ℝ)/4/W)*back r j τ (expectedResidualTrace j R))^4 ≤
      (pathCost (fun _ => 1) j R / W^j)^3 := by
  let x := back r j τ (expectedResidualTrace j R)
  let a := 3*(j:ℝ)/4
  have ha : 1 ≤ a := by unfold a; linarith [show (2:ℝ) ≤ j by exact_mod_cast hj]
  have ha' : 0 < a := by linarith
  change 0 < 1-a+(a/W)*x at hp
  have hx : 0 < x := pos_of_mul_pos_right (show 0 < a/W*x by linarith) (by positivity)
  have hh : x^j ≤ pathCost (fun _ => 1) j R := by
    have h := back_product hA hR hAR hr ht he j
    change (max 0 x)^j ≤ _ at h
    rwa [max_eq_right hx.le] at h
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ x/W-1 by linarith [div_pos hx hW]) ha
  rw [show 1+(x/W-1)=x/W by ring] at h
  have hb : 1-a+(a/W)*x = 1+a*(x/W-1) := by ring
  refine (pow_le_pow_left₀ hp.le (hb.le.trans h) 4).trans ?_
  rw [← Real.rpow_mul_natCast (div_pos hx hW).le,show a*(↑(4:ℕ):ℝ) = ↑(j*3:ℕ) by
    unfold a; push_cast; ring,Real.rpow_natCast,pow_mul]
  apply pow_le_pow_left₀ (by positivity) _ 3
  rw [div_pow]
  exact div_le_div_of_nonneg_right hh (by positivity)

theorem back_budget (hA : A.PosSemidef) (hr : 1 ≤ r) (hj : 2 ≤ j)
    (hrk : r < A.rank) (hn : r+j ≤ n) (hM : 0 < M) (hc : costOK r j M 1) :
    back r j (tailEigenvalueSum A hA.1 r) (expectedResidualTrace (r+j) A) ≤
      (1+M)*tailEigenvalueSum A hA.1 r := by
  classical
  let τ := tailEigenvalueSum A hA.1 r
  let W := (1+M)*τ
  have ht : 0 < τ := tailEigenvalueSum_pos hA hrk
  have hW : 0 < W := mul_pos (by positivity) ht
  let a := 3*(j:ℝ)/4
  have ha : 0 < a := by unfold a; have : 0 < j := (by omega); positivity
  let g := fun X : Matrix (Fin n) (Fin n) ℂ => back r j τ (expectedResidualTrace j X)
  let f := fun X : Matrix (Fin n) (Fin n) ℂ => if (A-X).PosSemidef then 1-a+(a/W)*g X else 0
  have h : expectation (fun X => 1-a+(a/W)*g X) r A ≤ 1 := by
    have hmono : expectation (fun X => 1-a+(a/W)*g X) r A ≤ expectation f r A :=
      expectation_mono hA (fun X _ hX => by simp [f,hX]) r
    refine hmono.trans (initial hA hr hrk hn hM one_pos hc f ?_)
    intro X hX hh
    unfold f at hh ⊢
    split
    next hAX => exact back_affine hA hX hAX hr ht rfl hj hW (by simpa only [ite_eq_left hAX] using hh)
    next hAX => simp [hAX] at hh
  rw [expectation_affine g _ _ _ hA] at h
  have he : expectation (expectedResidualTrace j) r A = expectedResidualTrace (r+j) A := by
    rw [expectedResidualTrace_eq_expectation,expectation_add]
    congr 2
    funext X
    exact expectedResidualTrace_eq_expectation j X
  have hg : expectation g r A = back r j τ (expectedResidualTrace (r+j) A) := by
    let d := exp (4/(9*(r:ℝ)))^j
    have hg' : g = fun X => 3*τ/2-d*(3*τ/2) + d*expectedResidualTrace j X := by
      funext X
      unfold g back d
      ring
    rw [hg',expectation_affine (expectedResidualTrace j) _ _ _ hA,he]
    unfold back d
    ring
  rw [hg] at h
  apply le_of_mul_le_mul_left _ (div_pos ha hW)
  change a/W * back r j τ _ ≤ a/W * W
  rw [div_mul_cancel₀ _ hW.ne']
  linarith

end
end RPC
