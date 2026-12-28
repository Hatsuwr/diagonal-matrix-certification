module
public import RPC.Drift
@[expose] public section

/-! Deterministic components of the subset obstruction.
    The Gaussian existence and the projection step are separate mathematical inputs. -/
open Proof Matrix Real
open scoped ComplexOrder
namespace RPC
noncomputable section

lemma harmonic {ι : Type} (s : Finset ι) (a b : ι → ℝ) {d : ℝ} (hd : 0 < d)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hab : ∀ i ∈ s, 1 ≤ a i*b i)
    (hs : ∑ i ∈ s, b i ≤ s.card*d) :
    (s.card:ℝ) ≤ d * ∑ i ∈ s, a i := by
  have h (i) (hi : i ∈ s) : 2*d ≤ d^2 * a i + b i := by
    have hp : 0 < b i := (hb i hi).lt_of_ne (by
      intro hx
      have hh := hab i hi
      rw [← hx,mul_zero] at hh
      norm_num at hh)
    apply le_of_mul_le_mul_right _ hp
    nlinarith [mul_le_mul_of_nonneg_left (hab i hi) (sq_nonneg d),sq_nonneg (b i-d)]
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ hd
  linarith

/-- Blocks need no independence. b is the projected squared norm and a is
the corresponding diagonal of the inverse Gram. w is the squared singular
value of the unselected part, with block minimum m. -/
theorem block_certificate {ι J : Type} (blocks : Finset J) (S : J → Finset ι)
    (a b w : ι → ℝ) (m : J → ℝ) {d loss total : ℝ} (hd : 0 < d)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, 1 ≤ a i*b i)
    (hs : ∀ j ∈ blocks, ∑ i ∈ S j, b i ≤ (S j).card*d)
    (hm : ∀ j ∈ blocks, 0 ≤ m j)
    (hw : ∀ j ∈ blocks, ∀ i ∈ S j, m j ≤ w i)
    (hcharge : total-loss ≤ ∑ j ∈ blocks, (S j).card * m j) :
    (total-loss)/d ≤ ∑ j ∈ blocks, ∑ i ∈ S j, w i * a i := by
  rw [div_le_iff₀ hd, mul_comm, Finset.mul_sum]
  refine hcharge.trans (Finset.sum_le_sum fun j hj => ?_)
  have h := harmonic (S j) a b hd (fun i _ => hb i) (fun i _ => hab i) (hs j hj)
  have h' : m j * ∑ i ∈ S j, a i ≤ ∑ i ∈ S j, w i*a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw j hj i hi) (ha i)
  rw [mul_comm _ (m j)]
  refine (mul_le_mul_of_nonneg_left h (hm j hj)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h' hd.le

lemma from_all_sets {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hk : k < A.rank) (L : ℝ)
    (hw : ∀ S : Finset (Fin n), S.card=k → 0 < pivotLaw A S →
       L ≤ (trace (setResidual A S)).re) :
    L ≤ expectedResidualTrace k A := by
  have h : expectation (fun _ => L) k A = L := by
    simpa using expectation_affine_trace L 0 k A hA
  rw [expectedResidualTrace_eq_expectation, ← h, expectation_eq_sum_pivotLaw hA hk,
    expectation_eq_sum_pivotLaw hA hk]
  refine Finset.sum_le_sum (fun S hS => ?_)
  rcases (pivotLaw_nonneg hA S).eq_or_lt with h0|h0
  · rw [← h0,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hw S (Finset.mem_powersetCard.mp hS).2 h0) h0.le

/-- A finite, properly rounded obstruction to a proposed constant. -/
theorem obstruction {n r k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    {C ε L : ℝ} (hk : k < A.rank) (hbudget : C*r/ε ≤ k)
    (hL : (1+ε) * tailEigenvalueSum A hA.1 r < L)
    (hw : ∀ S : Finset (Fin n), S.card=k → 0 < pivotLaw A S →
       L ≤ (trace (setResidual A S)).re) :
    (1+ε) * tailEigenvalueSum A hA.1 r <
      expectedResidualTrace (min n ⌈C*r/ε⌉₊) A :=
  hL.trans_le ((from_all_sets hA hk L hw).trans
    (expectedResidualTrace_antitone hA ((min_le_right _ _).trans (Nat.ceil_le.mpr hbudget))))

/-- Full C=2 on the class of inputs with at least 2/9 of their trace in the tail. -/
theorem fraction_two {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef)
    (hr : 1 ≤ r) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (h : 2*(trace A).re ≤ 9*tailEigenvalueSum A hA.1 r) :
    expectedResidualTrace (min n ⌈2*(r:ℝ)/ε⌉₊) A ≤ (1+ε)*tailEigenvalueSum A hA.1 r := by
  refine factor_two_reduction hA hr he he1 ?_
  by_cases hsmall : n ≤ 2*r
  · rw [expectedResidualTrace_eq_zero_of_rank_le hA ((rank_le_width A).trans hsmall)]
    exact mul_nonneg (by norm_num) (tailEigenvalueSum_nonneg hA r)
  by_cases hx : A.rank ≤ r
  · rw [expectedResidualTrace_eq_zero_of_rank_le hA (by omega)]
    exact mul_nonneg (by norm_num) (tailEigenvalueSum_nonneg hA r)
  let τ := tailEigenvalueSum A hA.1 r
  have ht : 0 < τ := tailEigenvalueSum_pos hA (by omega)
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  let e := fun j => expectedResidualTrace j A
  by_contra! hf
  change 2*τ < e (2*r) at hf
  have ha : Antitone e := fun _ _ hle => expectedResidualTrace_antitone hA hle
  have hm : 1 < (e (2*r)-τ)/τ := (lt_div_iff₀ ht).mpr (by linarith)
  have hi : (e 0-τ)/τ ≤ 7/2 := by
    rw [div_le_iff₀ ht]
    change expectedResidualTrace 0 A-τ ≤ _
    rw [expectedResidualTrace.eq_1]
    unfold τ
    linarith
  have hpos : 0 < (e 0-τ)/τ := (show 0 < (e (2*r)-τ)/τ by linarith).trans_le
    (div_le_div_of_nonneg_right (sub_le_sub (ha (Nat.zero_le _)) le_rfl) ht.le)
  have hF : F ((e 0-τ)/τ) ≤ F (7/2) := by
    rcases hi.eq_or_lt with h' | h'
    · rw [h']
    exact (F_strict hpos h').le
  have hlog : log (7/2) ≤ (9:ℝ)/7 := by
    rw [log_le_iff_le_exp (by norm_num),show (9:ℝ)/7 = 1+(1/7+1/7) by norm_num,exp_add,exp_add]
    have h1 : (2.718:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    have h2 := Real.add_one_le_exp (1/7)
    exact le_trans (by norm_num : (7:ℝ)/2 ≤ 2.718*((1/7+1)*(1/7+1)))
      (mul_le_mul h1 (mul_self_le_mul_self (by norm_num) h2) (by positivity) (exp_pos _).le)
  have hclock := clock ht hr0 e (mean_step hA hr (by omega))
    (fun j => ha (Nat.le_succ j)) (2*r) (by linarith)
  have hlast := F_strict (by norm_num : (0:ℝ)<1) hm
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hr0.ne'] at hclock
  change _ ≤ log (7/2)-1/(7/2) at hF
  change log 1-1/1 < _ at hlast
  rw [log_one] at hlast
  linarith

end
end RPC
