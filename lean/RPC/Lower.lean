module
public import RPC.Diagonal
@[expose] public section
namespace RPC
open Matrix Real Proof
open scoped ComplexOrder
noncomputable section
variable {n : ℕ} {H B : Finset (Fin n)} {x y ε τ : ℝ}

lemma stay_lower (he : 0 < ε) (he1 : ε ≤ 1) (ht : τ ≤ 1) (hx : 0 < x)
    (hy : 0 < y) (hj : Disjoint H B) (hu : (H.card:ℝ)*x = 2*ε)
    (k : ℕ) (hb : 1-ε/2+k*y ≤ (B.card:ℝ)*y) :
    (1+4*ε)⁻¹ ^ k ≤ expectation (failure ε τ) k (D H B x y) := by
  induction k generalizing B with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hb
    rw [expectation.eq_1, failure, Dtrace, ite_eq_left (by nlinarith), pow_zero]
  | succ k ih =>
    rw [Nat.cast_succ] at hb
    have hB : 1/2 ≤ (B.card:ℝ)*y := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    refine le_trans ?_ (split_step hx hy hj (by linarith) (failure ε τ) k
      (a:=0) (b:=(1+4*ε)⁻¹ ^ k)
      (fun i _ => nonneg_risk _ (Dpsd _ _ hx hy) _ _ _) ?_)
    · have hd : 0 < (H.card:ℝ)*x+B.card*y := by linarith
      rw [le_div_iff₀ hd, pow_succ, mul_zero,zero_add, mul_comm ((B.card:ℝ)*y)]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hB he.le]
    · intro i hi
      refine ih (hj.mono_right (Finset.erase_subset _ _)) ?_
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),
        Nat.cast_one]
      linarith

lemma mass_lower (he : 0 < ε) (he1 : ε ≤ 1) (ht : τ ≤ 1) (hx : 0 < x)
    (hy : 0 < y) (hj : Disjoint H B) (hu : (H.card:ℝ)*x ≤ 2*ε)
    (k : ℕ) (hb : 1-ε/2+k*y ≤ (B.card:ℝ)*y) :
    (2*((H.card:ℝ)*x)-3*ε)/ε-8*k*x ≤ expectation (failure ε τ) k (D H B x y) := by
  induction k generalizing H B with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hb
    rw [expectation.eq_1, failure, Dtrace]
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    split
    · exact (div_le_iff₀ he).mpr (by linarith)
    next h =>
      exact (div_le_iff₀ he).mpr (by nlinarith)
  | succ k ih =>
    rw [Nat.cast_succ] at hb ⊢
    have hB : 1/2 ≤ (B.card:ℝ)*y := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    let a := (2*((H.card:ℝ)*x)-3*ε)/ε-8*(k:ℝ)*x
    have hd : 0 < (H.card:ℝ)*x+B.card*y := by
      linarith [show 0 ≤ (H.card:ℝ)*x by positivity]
    refine le_trans ?_ (split_step hx hy hj (by linarith) (failure ε τ) k
      (a:=a-2*x/ε) (b:=a) ?_ ?_)
    · have hm : (H.card:ℝ)*x ≤ 4*ε*((H.card:ℝ)*x+B.card*y) := by
        nlinarith [mul_le_mul_of_nonneg_left hB he.le,
          show 0 ≤ ε*((H.card:ℝ)*x) by positivity]
      rw [le_div_iff₀ hd]
      unfold a
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hm hx.le]
    · intro i hi
      have hcard : ((H.erase i).card:ℝ) = H.card-1 := by
        rw [Finset.card_erase_of_mem hi,Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
      refine le_trans (le_of_eq ?_) (ih (hj.mono_left (Finset.erase_subset i H))
        (by rw [hcard]; linarith) (by linarith))
      rw [hcard]
      unfold a
      ring
    · intro i hi
      refine ih (hj.mono_right (Finset.erase_subset i B)) hu ?_
      rw [Finset.card_erase_of_mem hi,Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
      linarith

/-- In every sufficiently large dimension the very same instance pays both costs. -/
theorem hard_instance (r M k : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M)
    (he : 0 < ε) (he1 : ε ≤ 1) (hk : 2*(k:ℝ) ≤ ε*M) :
    ∃ (A : Matrix (Fin (r+M)) (Fin (r+M)) ℂ) (hA : A.PosSemidef),
      max (exp (-(4*ε*k))) (1-16*k*ε/r) ≤
        expectation (failure ε (tailEigenvalueSum A hA.1 r)) k A := by
  let H := headIndices (r+M) r
  let x := 2*ε/(r:ℝ)
  let y := 1/(M:ℝ)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  have hM' : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M from hM)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hj : Disjoint H Hᶜ := disjoint_compl_right
  have hc : H.card = r := card_headIndices (by omega)
  have hbc : Hᶜ.card = M := by rw [Finset.card_compl,Fintype.card_fin,hc]; omega
  have hu : (H.card:ℝ)*x = 2*ε := by rw [hc]; unfold x; field_simp
  have hby : (M:ℝ)*y=1 := by unfold y; field_simp
  have ht := Dstart (r:=r) hx hy hM hby
  have hb : 1-ε/2+k*y ≤ (Hᶜ.card:ℝ)*y := by
    rw [hbc,hby]
    unfold y
    field_simp
    linarith
  refine ⟨D H Hᶜ x y, Dpsd _ _ hx hy, max_le ?_ ?_⟩
  · refine le_trans ?_ (stay_lower he he1 ht hx hy hj hu k hb)
    rw [show -(4*ε*k) = (k:ℝ)*(-(4*ε)) by ring,exp_natCast_mul,exp_neg]
    exact pow_le_pow_left₀ (by positivity)
      ((inv_le_inv₀ (exp_pos _) (by positivity)).mpr (by linarith [add_one_le_exp (4*ε)])) _
  · refine le_trans (le_of_eq ?_) (mass_lower he he1 ht hx hy hj hu.le k hb)
    rw [hu]
    unfold x
    field_simp
    ring

theorem necessary (r M k : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M)
    (he : 0 < ε) (he1 : ε ≤ 1) (hk : 2*(k:ℝ) ≤ ε*M)
    {δ : ℝ} (hd : δ ≤ 1/2)
    (guarantee : ∀ (A : Matrix (Fin (r+M)) (Fin (r+M)) ℂ) (hA : A.PosSemidef),
      expectation (failure ε (tailEigenvalueSum A hA.1 r)) k A ≤ δ) :
    max ((r:ℝ)/(32*ε)) (-log δ/(4*ε)) ≤ k := by
  obtain ⟨A,hA,h⟩ := hard_instance r M k hr hM he he1 hk
  obtain ⟨h1,h2⟩ := max_le_iff.mp (h.trans (guarantee A hA))
  have hd' : 0 < δ := (exp_pos _).trans_le h1
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r from hr)
  rw [← Real.le_log_iff_exp_le hd'] at h1
  have h3 : 1/2 ≤ 16*k*ε/r := by linarith
  rw [le_div_iff₀ hr'] at h3
  rw [max_le_iff,div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

end
end RPC
