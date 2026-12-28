module

public import P10.ArcBase
public import Mathlib.NumberTheory.Niven
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

@[expose] public section

/-! Strict approximations from above with arbitrarily small numerator error. -/
noncomputable section
open Real
namespace P10.Arc

lemma arrange {x δ : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) {j : ℤ}
    (hl : n*x < (j:ℝ)) (hu : (j:ℝ)-n*x < δ) :
    ∃ n m : ℕ, 0 < n ∧ n*x < (m:ℝ) ∧ (m:ℝ)-n*x < δ := by
  have hj : 0 < j := by exact_mod_cast (mul_nonneg (Nat.cast_nonneg n) hx).trans_lt hl
  have hj' : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj.le
  exact ⟨n,j.toNat,hn,by simpa only [hj'] using hl,
    by simpa only [hj'] using hu⟩

lemma arrange_other {x δ : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) {j : ℤ}
    (hl : (j:ℝ) < n*x) (hu : n*x-(j:ℝ) < δ) (hδ : δ ≤ 1) :
    ∃ n m : ℕ, 0 < n ∧ n*x < (m:ℝ) ∧ (m:ℝ)-n*x < δ := by
  let b := n*x-(j:ℝ)
  have hb : 0 < b := sub_pos.mpr hl
  have hb' : b < 1 := hu.trans_le hδ
  have h₀ : 1 < 1/b := (lt_div_iff₀ hb).mpr (by simpa)
  let k := ⌈1/b⌉₊ - 1
  have hk : 1 < ⌈1/b⌉₊ := by
    exact_mod_cast h₀.trans_le (Nat.le_ceil _)
  have he : (k:ℝ) = ⌈1/b⌉₊ - (1:ℝ) := by
    rw [show k=⌈1/b⌉₊-1 from rfl,Nat.cast_sub (by omega),Nat.cast_one]
  have h₁ : k*b < 1 := (lt_div_iff₀ hb).mp (by rw [he]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/b)])
  have h₂ : 1 ≤ (k+1:ℝ)*b := (div_le_iff₀ hb).mp (by rw [he,sub_add_cancel]; exact Nat.le_ceil _)
  apply arrange hx (Nat.mul_pos (show 0 < k by unfold k; omega) hn) (j:=k*j+1)
  · push_cast
    unfold b at h₁
    linarith only [h₁]
  · push_cast
    unfold b at h₂
    linarith only [h₂, hu]

theorem from_above {x δ : ℝ} (hx : 0 ≤ x) (hi : Irrational x) (hδ : 0 < δ) :
    ∃ n m : ℕ, 0 < n ∧ n*x < (m:ℝ) ∧ (m:ℝ)-n*x < δ := by
  let z := min δ 1
  have hz : 0 < z := lt_min hδ zero_lt_one
  obtain ⟨N,hN⟩ := exists_nat_gt (1/z)
  have hp : 0 < N := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < 1/z) hN
  obtain ⟨n,hn,_,ha⟩ := Real.exists_nat_abs_mul_sub_round_le x hp
  have hh : 1 / ((N:ℝ)+1) < z := by
    have h := (div_lt_iff₀ hz).mp hN
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hw := abs_lt.mp (ha.trans_lt hh)
  have hh' : ∃ n m : ℕ, 0 < n ∧ n*x < (m:ℝ) ∧ (m:ℝ)-n*x < z := by
    rcases lt_or_gt_of_ne ((hi.natCast_mul hn.ne').ne_int (round (n*x))) with hl|hl
    · exact arrange hx hn hl (by linarith only [hw.1])
    · exact arrange_other hx hn hl hw.2 (min_le_right _ _)
  obtain ⟨n,m,hh,h₁,h₂⟩ := hh'
  exact ⟨n,m,hh,h₁,h₂.trans_le (min_le_left _ _)⟩

theorem quarter_irrational : Irrational (width (1/2) / π) := by
  intro h
  obtain ⟨q,hq⟩ := h
  have he : sin (width (1/2)) = 1/4 := by
    unfold width
    rw [sin_arcsin (by norm_num) (by norm_num)]
    norm_num
  have hq' : width (1/2) = (q:ℝ)*π := (div_eq_iff pi_ne_zero).mp hq.symm
  have hv := niven_sin ⟨q,hq'⟩ ⟨(1/4:ℚ),by norm_num [he]⟩
  norm_num [he] at hv

#print axioms from_above
#print axioms quarter_irrational
end P10.Arc
