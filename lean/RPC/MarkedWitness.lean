module

public import RPC.SignedCapture
public import RPC.Avoidance
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

open Matrix Finset
open scoped ComplexOrder
noncomputable section
namespace Capture
namespace MarkedWitness

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}

/-- The occurrence of 'none' at each index denotes its own private label. -/
def label (c : I → Option (Fin r)) (i : I) : Sum (Fin r) I :=
  match c i with
  | some a => Sum.inl a
  | none => Sum.inr i

omit [Fintype I] [DecidableEq I] in
theorem same_label (c : I → Option (Fin r)) {i j : I} (h : i ≠ j) :
    label c i = label c j ↔ c i ≠ none ∧ c i = c j := by
  cases hi : c i <;> cases hj : c j <;> simp [label, hi, hj, h]

/- Off-diagonal Gram matching for the exact oracle; the sufficient avoidance
    predicate is the right-hand conflict predicate without weight tests. -/
omit [Fintype I] in
theorem gram_offdiag_zero_iff (d : I → ℝ) (s : I → Bool)
    (c : I → Option (Fin r)) {i j : I} (hij : i ≠ j)
    (hi : 0 < d i) (hj : 0 < d j) :
    gram d (label c) s i j = 0 ↔ ¬ (c i ≠ none ∧ c i = c j) := by
  have ha (i : I) (h : 0 < d i) : amp d s i ≠ 0 := by
    unfold amp
    apply mul_ne_zero (ne_of_gt (Real.sqrt_pos.2 h))
    unfold sgn
    split <;> norm_num
  rw [← same_label c hij]
  by_cases he : label c i = label c j
  · simp [gram, he, ha i hi, ha j hj]
  · simp [gram, he]

/- For nonnegative weights, exact equality with the zero off-diagonal
    answer admits zero-endpoint edges as well as nonconflicting labels. -/
omit [Fintype I] in
theorem gram_offdiag_zero (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (s : I → Bool) (c : I → Option (Fin r)) {i j : I} (hij : i ≠ j) :
    gram d (label c) s i j = 0 ↔
      d i = 0 ∨ d j = 0 ∨ ¬ Avoidance.bad (c i) (c j) := by
  by_cases hi : d i = 0
  · simp [hi, gram, amp]
  by_cases hj : d j = 0
  · simp [hj, gram, amp]
  simpa only [hi, hj, false_or, Avoidance.bad] using
    gram_offdiag_zero_iff d s c hij (lt_of_le_of_ne (hd i) (fun e => hi e.symm))
      (lt_of_le_of_ne (hd j) (fun e => hj e.symm))

/- The forced-column condition is sufficient, not equivalent to exact match. -/
omit [Fintype I] in
theorem clear_edge_zero (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (s : I → Bool) (c : I → Option (Fin r)) {S : Finset I} {G : List (I × I)}
    (hc : Avoidance.clear S G c) {i j : I} (hij : i ≠ j) (he : (i,j) ∈ G) :
    gram d (label c) s i j = 0 :=
  (gram_offdiag_zero d hd s c hij).2 (Or.inr (Or.inr (hc.2 i j he)))

omit [Fintype I] in
theorem clear_column_zero (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (s : I → Bool) (c : I → Option (Fin r)) {S : Finset I} {G : List (I × I)}
    (hc : Avoidance.clear S G c) {i j : I} (hij : i ≠ j) (hj : j ∈ S) :
    gram d (label c) s i j = 0 := by
  refine (gram_offdiag_zero d hd s c hij).2 (Or.inr (Or.inr ?_))
  intro hb
  change c i ≠ none ∧ c i = c j at hb
  exact hb.1 (hb.2.trans (hc.1 j hj))

def privateWeight (d : I → ℝ) (c : I → Option (Fin r)) (i : I) : ℝ :=
  if c i = none then d i else 0

def markedMass (d : I → ℝ) (c : I → Option (Fin r)) : ℝ :=
  ∑ i, if c i = none then 0 else d i

omit [DecidableEq I] in
theorem markedMass_eq_msum (d : I → ℝ) (c : I → Option (Fin r)) :
    markedMass d c = Avoidance.msum d c := by
  unfold markedMass Avoidance.msum
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i = none <;> simp [Avoidance.marked, Avoidance.bit, h]

def shared (d : I → ℝ) (s : I → Bool) (c : I → Option (Fin r)) :
    Matrix (Fin r) I ℂ :=
  Matrix.of fun a i => if c i = some a then (amp d s i : ℂ) else 0

def approx (d : I → ℝ) (s : I → Bool) (c : I → Option (Fin r)) :
    Matrix I I ℂ := (shared d s c)ᴴ * shared d s c

omit [Fintype I] [DecidableEq I] in
private theorem approx_apply (d : I → ℝ) (s : I → Bool)
    (c : I → Option (Fin r)) (i j : I) :
    approx d s c i j =
      match c i, c j with
      | some a, some b =>
          if a = b then ((amp d s i * amp d s j : ℝ) : ℂ) else 0
      | _, _ => 0 := by
  rw [approx, Matrix.mul_apply]
  cases hi : c i with
  | none => simp [shared, Matrix.conjTranspose_apply, hi]
  | some a =>
    cases hj : c j with
    | none => simp [shared, Matrix.conjTranspose_apply, hj]
    | some b =>
      rw [Finset.sum_eq_single a]
      · simp [shared, Matrix.conjTranspose_apply, hi, hj,
          eq_comm (a := b) (b := a)]
      · intro k _ hk
        simp [shared, Matrix.conjTranspose_apply, hi, Ne.symm hk]
      · simp

omit [Fintype I] in
theorem decompose (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (s : I → Bool) (c : I → Option (Fin r)) :
    gram d (label c) s =
      approx d s c + Matrix.diagonal (fun i => (privateWeight d c i : ℂ)) := by
  ext i j
  rw [Matrix.add_apply, approx_apply]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Capture.fixed_diag d hd (label c) s i]
    have hs : amp d s i * amp d s i = d i := by
      rw [← sq, amp, mul_pow, Real.sq_sqrt (hd i), sign_sq, mul_one]
    cases hi : c i <;> simp [hi, privateWeight, hs]
  · rw [Matrix.diagonal_apply_ne _ hij, add_zero]
    cases hi : c i <;> cases hj : c j <;> simp [gram, label, hi, hj, hij]

omit [DecidableEq I] in
theorem rank_approx (d : I → ℝ) (s : I → Bool) (c : I → Option (Fin r)) :
    (approx d s c).rank ≤ r := by
  unfold approx
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa using Matrix.rank_le_card_width ((shared d s c)ᴴ))

omit [Fintype I] [DecidableEq I] in
theorem approx_psd (d : I → ℝ) (s : I → Bool) (c : I → Option (Fin r)) :
    (approx d s c).PosSemidef := by
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq I] in
private theorem sum_private (d : I → ℝ) (c : I → Option (Fin r)) :
    (∑ i, privateWeight d c i) = (∑ i, d i) - markedMass d c := by
  have he : (∑ i, privateWeight d c i) + markedMass d c = ∑ i, d i := by
    unfold markedMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : c i = none <;> simp [privateWeight, h]
  linarith

omit [DecidableEq I] in
private theorem energy_nonneg (U V : Matrix I I ℂ) :
    0 ≤ energyCost U V := by
  unfold energyCost
  exact div_nonneg (add_nonneg (Capture.nn U) (Capture.nn V)) (by norm_num)

private theorem nuclear_nonneg' (X : Matrix I I ℂ) : 0 ≤ nuclear X := by
  unfold nuclear
  apply le_csInf
  · exact ⟨energyCost X 1, X, 1, by simp, rfl⟩
  · rintro x ⟨U,V,_,rfl⟩
    exact energy_nonneg U V

omit [DecidableEq I] in
private theorem nuclear_le_factor {X U V : Matrix I I ℂ}
    (h : X = U * Vᴴ) : nuclear X ≤ energyCost U V := by
  unfold nuclear
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨U',V',_,rfl⟩
    exact energy_nonneg U' V'
  · exact ⟨U,V,h,rfl⟩

private theorem trace_diag_real (q : I → ℝ) :
    (Matrix.diagonal (fun i => (q i : ℂ))).trace.re = ∑ i, q i := by
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re]

theorem nuclear_diag (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) :
    nuclear (Matrix.diagonal (fun i => (q i : ℂ))) = ∑ i, q i := by
  let D : Matrix I I ℂ := Matrix.diagonal (fun i => (q i : ℂ))
  let U : Matrix I I ℂ := Matrix.diagonal (fun i => (Real.sqrt (q i) : ℂ))
  have hU : Uᴴ = U := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [U, Matrix.conjTranspose_apply]
    · simp [U, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne,
        h, Ne.symm h]
  have hUU : U * U = D := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst j
        simp only [U, D, Matrix.diagonal_apply_eq]
        have hs : Real.sqrt (q i) * Real.sqrt (q i) = q i := by
          nlinarith only [Real.sq_sqrt (hq i)]
        exact_mod_cast hs
      · simp [U, D, Matrix.diagonal_apply_ne, h]
    · intro k _ hki
      simp [U, Matrix.diagonal_apply_ne, Ne.symm hki]
    · simp
  have hcost : energyCost U U = ∑ i, q i := by
    simp only [energyCost, hU, hUU, D, trace_diag_real]
    ring
  apply le_antisymm
  · rw [← hcost]
    apply nuclear_le_factor
    rw [hU, hUU]
  · have hh := Capture.dual D (0 : Matrix I I ℂ) 0
      (by simp) (by simp) (by simp)
    simpa [D, trace_diag_real] using hh

theorem residual_cost (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (s : I → Bool) (c : I → Option (Fin r)) :
    nuclear (gram d (label c) s - approx d s c) =
      (∑ i, d i) - markedMass d c := by
  rw [decompose d hd s c, add_sub_cancel_left, nuclear_diag, sum_private]
  intro i
  by_cases h : c i = none <;> simp [privateWeight, h, hd i]

theorem rank_cost_witness (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i, d i = 1)
    (s : I → Bool) (c : I → Option (Fin r)) :
    ∃ B : Matrix I I ℂ, B.PosSemidef ∧ B.rank ≤ r ∧
      nuclear (gram d (label c) s - B) = 1 - markedMass d c := by
  refine ⟨approx d s c, approx_psd d s c, rank_approx d s c, ?_⟩
  rw [residual_cost d hd s c, h1]

/-- Variational target uses exactly Capture.nuclear, not a separate norm. -/
def rankTail (k : ℕ) (A : Matrix I I ℂ) : ℝ :=
  sInf {x | ∃ B : Matrix I I ℂ, B.rank ≤ k ∧ x = nuclear (A-B)}

theorem rankTail_le (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i, d i = 1)
    (s : I → Bool) (c : I → Option (Fin r)) :
    rankTail r (gram d (label c) s) ≤ 1 - markedMass d c := by
  obtain ⟨B, _, hk, hc⟩ := rank_cost_witness d hd h1 s c
  unfold rankTail
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨B', _, rfl⟩
    exact nuclear_nonneg' _
  · exact ⟨B, hk, hc.symm⟩

/-- Explicit remaining bridge if the paper defines its target spectrally:
    show its spectral tail is bounded by this variational infimum
    (standard Eckart–Young–Mirsky identification plus norm equivalence).
    If the paper uses rankTail directly, no spectral bridge is necessary. -/
theorem spectral_tail_of_bridge
    (tau : ℕ → Matrix I I ℂ → ℝ)
    (bridge : ∀ A : Matrix I I ℂ, A.PosSemidef → tau r A ≤ rankTail r A)
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i, d i = 1)
    (s : I → Bool) (c : I → Option (Fin r)) :
    tau r (gram d (label c) s) ≤ 1 - markedMass d c := by
  exact (bridge _ (Capture.positive d (label c) s)).trans (rankTail_le d hd h1 s c)

/-- A necessary success threshold on the complement of the low-marked-mass event.
    The lower-tail exception in Avoidance is non-strict, so hM is strict. -/
theorem success_cutoff {p v u t eps M loss tail : ℝ}
    (heps : 0 ≤ eps) (hM : p-v < M) (htail : tail ≤ 1-M)
    (hgap : (1+eps)*(1-p+v) ≤ 1-u-t) (hs : loss ≤ (1+eps)*tail) :
    loss ≤ 1-u-t := by
  refine hs.trans ((mul_le_mul_of_nonneg_left (htail.trans ?_) (by linarith)).trans hgap)
  linarith

end MarkedWitness
end Capture

#print axioms Capture.MarkedWitness.rank_cost_witness
#print axioms Capture.MarkedWitness.rankTail_le
