module
public import RPC.Risk
@[expose] public section

/-! A two-height diagonal family for the lower half of the one-run theorem.
    The indices need not be consecutive. The actual matrix recursion is used throughout. -/
namespace RPC
open Matrix Real Proof
open scoped ComplexOrder
noncomputable section
variable {n : ℕ} {H B : Finset (Fin n)} {x y ε τ : ℝ}

def D (H B : Finset (Fin n)) (x y : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => (((if i ∈ H then x else 0) + (if i ∈ B then y else 0) : ℝ) : ℂ)

lemma Ddiag (H B : Finset (Fin n)) (x y : ℝ) (i : Fin n) :
    (D H B x y i i).re = (if i ∈ H then x else 0) + (if i ∈ B then y else 0) := by
  simp [D]

lemma Dpsd (H B : Finset (Fin n)) (hx : 0 < x) (hy : 0 < y) :
    (D H B x y).PosSemidef := by
  refine posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr ?_
  split_ifs <;> positivity

lemma Dtrace (H B : Finset (Fin n)) (x y : ℝ) :
    (trace (D H B x y)).re = (H.card:ℝ)*x+B.card*y := by
  rw [re_trace_eq_sum_diag]
  simp [Ddiag, Finset.sum_add_distrib, Finset.sum_ite_mem]

lemma Dstep (H B : Finset (Fin n)) (x y : ℝ) (i : Fin n) :
    pivotStep (D H B x y) i = D (H.erase i) (B.erase i) x y := by
  ext j l
  by_cases h : j = i
  · subst j
    by_cases g : l = i
    · subst l
      simp [pivotStep, D, vecMulVec, smul_eq_mul, ← mul_assoc]
    · simp [pivotStep, D, vecMulVec, diagonal_apply, Ne.symm g]
  by_cases h' : j = l
  · subst l
    simp [pivotStep, D, vecMulVec, diagonal_apply, h]
  simp [pivotStep, D, vecMulVec, diagonal_apply, h, h']

lemma split_step (hx : 0 < x) (hy : 0 < y) (hj : Disjoint H B)
    (ht : 0 < (B.card:ℝ)*y) (f : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (k : ℕ) {a b : ℝ}
    (ha : ∀ i ∈ H, a ≤ expectation f k (D (H.erase i) B x y))
    (hb : ∀ i ∈ B, b ≤ expectation f k (D H (B.erase i) x y)) :
    ((H.card:ℝ)*x*a+B.card*y*b)/(H.card*x+B.card*y) ≤
      expectation f (k+1) (D H B x y) := by
  have hT : 0 < (H.card:ℝ)*x+B.card*y := add_pos_of_nonneg_of_pos (by positivity) ht
  have h0 : D H B x y ≠ 0 := by
    intro he
    rw [← Dtrace, he] at hT
    simp at hT
  rw [expectation.eq_2, ite_eq_right h0, Dtrace]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hT.le
  have hsum : (H.card:ℝ)*x*a+B.card*y*b =
      ∑ i : Fin n, ((if i ∈ H then x*a else 0) + (if i ∈ B then y*b else 0)) := by
    simp [Finset.sum_add_distrib, Finset.sum_ite_mem, mul_assoc]
  rw [hsum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Ddiag, Dstep]
  by_cases hi : i ∈ H
  · have hn := Finset.disjoint_left.mp hj hi
    simpa [hi,hn,Finset.erase_eq_of_notMem hn] using mul_le_mul_of_nonneg_left (ha i hi) hx.le
  by_cases hi' : i ∈ B
  · simpa [hi,hi',Finset.erase_eq_of_notMem hi] using mul_le_mul_of_nonneg_left (hb i hi') hy.le
  simp [hi,hi']

lemma nonneg_risk (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) (ε τ : ℝ) (k : ℕ) :
    0 ≤ expectation (failure ε τ) k A := by
  have h : expectation (fun _ => 0) k A ≤ expectation (failure ε τ) k A := by
    refine expectation_mono hA (fun X _ _ => ?_) _
    unfold failure
    split <;> norm_num
  have hh := expectation_scale (failure ε τ) 0 k hA
  simp only [zero_mul] at hh
  rwa [hh] at h

lemma Dstart {r M : ℕ} (hx : 0 < x) (hy : 0 < y) (_hM : 0 < M)
    (hy' : (M:ℝ)*y=1) :
    let S := headIndices (r+M) r
    tailEigenvalueSum (D S Sᶜ x y) (Dpsd _ _ hx hy).1 r ≤ 1 := by
  intro S
  have hc : S.card = r := card_headIndices (by omega)
  have hb : Sᶜ.card = M := by rw [Finset.card_compl, Fintype.card_fin, hc]; omega
  refine (tail_le_lastDiag (Dpsd S Sᶜ hx hy) r 1).trans_eq ?_
  unfold lastDiag
  change (∑ i ∈ Sᶜ, _) = _
  calc
    _ = ∑ _i ∈ Sᶜ, y := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_compl.mp hi
      simp [Ddiag, hi',hi]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul,hb,hy']

end
end RPC
