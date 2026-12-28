module

public import RPC.SpectralSorted
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Finset
noncomputable section
namespace UpperDetection

variable {I J : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem sum_sq_cauchy (S : Finset I) (x : I → ℝ) :
    (∑ i ∈ S, x i)^2 ≤ (S.card : ℝ) * (∑ i ∈ S, (x i)^2) := by
  simpa [mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq S x (fun _ => (1 : ℝ)))

omit [Fintype I] [DecidableEq I] in
/-- Centered spectral energy. S is the top spectral group at the caller;
    the inequality itself holds for every partition. -/
theorem centered_energy (x : I → ℝ) (S T : Finset I)
    (ha : ∑ i ∈ S, x i = -(∑ i ∈ T, x i)) :
    ((S.card : ℝ) + T.card) * (∑ i ∈ S, x i)^2 ≤
      ((S.card : ℝ) * T.card) * ((∑ i ∈ S, (x i)^2) + ∑ i ∈ T, (x i)^2) := by
  let a : ℝ := S.card
  let b : ℝ := T.card
  let u : ℝ := ∑ i ∈ S, x i
  let v : ℝ := ∑ i ∈ T, x i
  let X : ℝ := ∑ i ∈ S, (x i)^2
  let Y : ℝ := ∑ i ∈ T, (x i)^2
  have hS : u^2 ≤ a*X := sum_sq_cauchy S x
  have hT : u^2 ≤ b*Y := by
    change (∑ i ∈ S, x i)^2 ≤ _
    rw [ha, neg_sq]
    exact sum_sq_cauchy T x
  have han : 0 ≤ a := Nat.cast_nonneg _
  have hbn : 0 ≤ b := Nat.cast_nonneg _
  change (a+b)*u^2 ≤ (a*b)*(X+Y)
  calc
    _ = b*u^2+a*u^2 := by ring
    _ ≤ b*(a*X)+a*(b*Y) :=
      add_le_add (mul_le_mul_of_nonneg_left hS hbn) (mul_le_mul_of_nonneg_left hT han)
    _ = _ := by ring

omit [Fintype I] [DecidableEq I] in
/-- Ordered-hit cardinality inequality, with all denominators cleared.
    P indexes exactly the nonzero off-diagonal terms. The caller supplies
    the Frobenius-to-spectrum identity and the PSD per-entry bound. -/
theorem hit_count (x : I → ℝ) (S T : Finset I) (P : Finset J) (w : J → ℝ)
    (n : ℝ) (hn : 0 < n) (hcard : (S.card : ℝ) + T.card = n)
    (ha : ∑ i ∈ S, x i = -(∑ i ∈ T, x i))
    (henergy : (∑ i ∈ S, (x i)^2) + ∑ i ∈ T, (x i)^2 = ∑ p ∈ P, w p)
    (hw : ∀ p ∈ P, w p ≤ n⁻¹^2) :
    n^3 * (∑ i ∈ S, x i)^2 ≤ ((S.card : ℝ) * T.card) * P.card := by
  have h := centered_energy x S T ha
  rw [hcard, henergy] at h
  have hP : (∑ p ∈ P, w p) ≤ (P.card : ℝ) * n⁻¹^2 := by
    calc
      _ ≤ ∑ _p ∈ P, n⁻¹^2 := Finset.sum_le_sum hw
      _ = _ := by simp
  have hc : 0 ≤ (S.card : ℝ) * T.card := by positivity
  have h0 := h.trans (mul_le_mul_of_nonneg_left hP hc)
  have h1 := mul_le_mul_of_nonneg_right h0 (sq_nonneg n)
  calc
    _ = (n * (∑ i ∈ S, x i)^2) * n^2 := by ring
    _ ≤ (((S.card : ℝ) * T.card) * ((P.card : ℝ) * n⁻¹^2)) * n^2 := h1
    _ = _ := by field_simp

/-- Active-block mass step after at least one active eigenvalue is
    selected among the r top slots, so at most r−1 inactive slots enter. -/
theorem active_support {n r a K L : ℝ} (hn : 0 < n)
    (hL : L ≤ a/n) (hK : K ≤ L+(r-1)/n) : n*(K-r/n)+1 ≤ a := by
  have h : K ≤ (a+r-1)/n := by
    calc
      K ≤ L+(r-1)/n := hK
      _ ≤ a/n+(r-1)/n := add_le_add hL le_rfl
      _ = (a+r-1)/n := by
        rw [← add_div]
        ring
  have hk := (le_div_iff₀ hn).mp h
  have hz : n*(r/n) = r := by field_simp
  rw [mul_sub, hz]
  linarith

end UpperDetection
