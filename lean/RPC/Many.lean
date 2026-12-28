module
public import RPC.Five
public import Mathlib.Analysis.Convex.Mul
@[expose] public section

/-! Retaining the individual backward factors as suggested by Dot 1.
This step is on the actual process. Convexity acts on conditional means. -/
namespace RPC.Block
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r k : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {a c x τ : ℝ}

def Q (a c : ℝ) (k : ℕ) (x : ℝ) :=
  ∏ i ∈ range k, support a c (2*(i+1)) x

lemma q_nonneg (a c : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ Q a c k x :=
  prod_nonneg fun _ _ => le_max_left _ _

lemma shape (a c : ℝ) (k : ℕ) : Monotone (Q a c k) ∧ ConvexOn ℝ Set.univ (Q a c k) := by
  induction k with
  | zero =>
    have e : Q a c 0 = fun _ => 1 := by ext; simp [Q]
    rw [e]
    exact ⟨monotone_const,convexOn_const _ (convex_univ)⟩
  | succ k ih =>
    let f := support a c (2*(k+1))
    have h0 (z : ℝ) : 0 ≤ f z := le_max_left _ _
    have hpow : 0 ≤ c^(2*(k+1)) := by rw [pow_mul]; positivity
    have hf : Monotone f := by
      intro z w h
      exact max_le_max le_rfl (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) hpow))
    have hg : ConvexOn ℝ Set.univ f := by
      have ha : ConvexOn ℝ Set.univ (fun x : ℝ => a+c^(2*(k+1))*(x-a)) := by
        refine ⟨convex_univ,?_⟩
        intro x hx y hy u v hu hv huv
        simp only [smul_eq_mul]
        apply le_of_eq
        linarith only [congrArg (fun z : ℝ => z*(a-c^(2*(k+1))*a)) huv]
      exact (convexOn_const (0:ℝ) convex_univ).sup ha
    have e : Q a c (k+1) = Q a c k * f := by
      ext z
      rw [Q,prod_range_succ]; rfl
    rw [e]
    exact ⟨ih.1.mul hf (q_nonneg a c k) h0, ih.2.mul hg
      (fun _ _ => q_nonneg _ _ _ _) (fun _ _ => h0 _) ((ih.1.monotoneOn _).monovaryOn (hf.monotoneOn _))⟩

theorem path_lower (hA : A.PosSemidef) (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hr : 1 ≤ r) (ht : 0 < τ) (he : tailEigenvalueSum A hA.1 r = τ) (k : ℕ) :
    Q (3*τ/2) (exp (4/(9*(r:ℝ)))) k (expectedResidualTrace k R) ≤
      pathCost (fun _ => 1) k R := by
  let a := 3*τ/2
  let c := exp (4/(9*(r:ℝ)))
  have hc : 1 ≤ c := one_le_exp_iff.mpr (by positivity)
  induction k generalizing R with
  | zero => simp [Q,pathCost]
  | succ k ih =>
    let X := expectedResidualTrace (k+1) R
    have ht0 := re_trace_nonneg hR
    have hT : support a c (2*(k+1)) X ≤ (trace R).re := by
      apply max_le ht0
      rcases le_total a X with hx|hx
      · exact trace_back hA hR hAR hr ht he _ hx
      have hu := mul_le_mul_of_nonneg_right (one_le_pow₀ hc (n:=2*(k+1))) (sub_nonneg.mpr hx)
      have hx' : X ≤ (trace R).re := expectedResidualTrace_antitone hR (show 0 ≤ k+1 by omega)
      linarith
    rw [Q,prod_range_succ,pathCost]
    change Q a c k X * support a c (2*(k+1)) X ≤ _
    by_cases hne : R=0
    · have hz : (trace R).re=0 := by simp [hne]
      have hs := le_antisymm (hT.trans hz.le) (show 0 ≤ support a c (2*(k+1)) X from le_max_left _ _)
      rw [hs,hz,mul_zero,zero_mul]
    let w := fun i => (R i i).re/(trace R).re
    let z := fun i => expectedResidualTrace k (pivotStep R i)
    have hw : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ w i :=
      fun i _ => div_nonneg (re_diag_nonneg hR i) ht0
    have hw' : ∑ i, w i = 1 := sum_weight_eq_one hR hne
    have hX : X = ∑ i, w i*z i := by unfold X; rw [expectedResidualTrace.eq_2,ite_eq_right hne]
    have hmean := (shape a c k).2.map_sum_le hw hw' (p:=z) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul,← hX] at hmean
    rw [mul_comm (Q a c k X)]
    apply mul_le_mul hT _ (q_nonneg _ _ _ _) ht0
    refine hmean.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi))
    apply ih (pivotStep_posSemidef hR i)
    rw [show A-pivotStep R i=(A-R)+(R-pivotStep R i) by abel]
    exact hAR.add (sub_pivotStep_posSemidef hR i)

end
end RPC.Block
