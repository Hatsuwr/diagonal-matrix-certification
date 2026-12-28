module

public import RPC.MarkedWitness

@[expose] public section

open Finset Matrix
noncomputable section
namespace Paper10SingleTape

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}
local notation "SC" => (Fintype.card (I → Bool) : ℝ)

def signAvg (f : (I → Bool) → ℝ) : ℝ := (∑ s, f s) / SC

private theorem signCount_pos : 0 < (Fintype.card (I → Bool) : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I → Bool))

theorem signAvg_congr_le {f g : (I → Bool) → ℝ} (h : ∀ s, f s ≤ g s) :
    signAvg f ≤ signAvg g := by
  unfold signAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h s)
    (signCount_pos (I := I)).le

theorem signAvg_compl (f : (I → Bool) → ℝ) :
    signAvg (fun s => 1-f s) = 1-signAvg f := by
  unfold signAvg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sub_div, div_self (ne_of_gt (signCount_pos (I := I)))]

/-- Capture.arbitrary's finite sign count becomes a probability. -/
theorem normalized_cutoff (B : Matrix I I ℂ) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (h1 : ∑ i, d i = 1) (x : I → Avoidance.Label r)
    (U : Finset I) (hr : B.rank ≤ U.card)
    (q : ℝ) (hq : 0 ≤ q) (hi : ∀ i ∈ U, q ≤ d i) (ho : ∀ i ∉ U, d i ≤ q)
    {η t : ℝ} (hη : 0 ≤ η) (he : ∀ i, d i ≤ η) (ht : 0 < t) :
    signAvg (fun s => Avoidance.bit
      (Capture.nuclear (Capture.gram d (Capture.MarkedWitness.label x) s-B) ≤
        1-(∑ i ∈ U, d i)-t)) ≤
      (2*(η*(∑ i ∈ U, d i)))/(2*(η*(∑ i ∈ U, d i))+t^2) := by
  have h := Capture.arbitrary B d hd h1 (Capture.MarkedWitness.label x) U
    hr q hq hi ho hη he ht
  let V := 2*(η*(∑ i ∈ U, d i))
  have hv : 0 ≤ V := mul_nonneg (by norm_num)
    (mul_nonneg hη (Finset.sum_nonneg fun i _ => hd i))
  have hz : 0 < V+t^2 := by positivity
  unfold signAvg Avoidance.bit
  change (∑ s : I → Bool, if Capture.nuclear
      (Capture.gram d (Capture.MarkedWitness.label x) s-B) ≤
        1-(∑ i ∈ U, d i)-t then (1:ℝ) else 0) / SC ≤ V/(V+t^2)
  apply (le_div_iff₀ hz).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (signCount_pos (I := I))).2
  simpa [V, mul_comm] using h

def good (d : I → ℝ) (S : Finset I) (G : List (I × I)) (p v : ℝ)
    (x : I → Avoidance.Label r) : ℝ :=
  Avoidance.bit (Avoidance.clear S G x) * Avoidance.bit (p-v < Avoidance.msum d x)

def deficit (S : Finset I) (N : I → Finset I) (p η σ : ℝ) (r : ℕ) : ℝ :=
  σ+η*((S.card:ℝ)*p+(∑ i,((N i).card:ℝ))*(p^2/r))

/-- Relative good mass. No division by Pr(clear). -/
theorem good_mass {p η σ v : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset I) (G : List (I × I)) (N : I → Finset I)
    (hn : ∀ i, i ∉ N i)
    (he : ∀ i a b, (a,b) ∈ G → (a=i → b ∈ N i) ∧ (b=i → a ∈ N i))
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i, d i = 1) (hm : ∀ i, d i ≤ η)
    (hs : 0 < σ) (hs' : σ^2 = p*(1-p)*η) (hv : 0 < v) :
    (1-deficit S N p η σ r/v) * Avoidance.prob p S G r ≤
      Avoidance.avg p (good (r := r) d S G p v) := by
  let bad := fun x : I → Avoidance.Label r =>
    Avoidance.bit (Avoidance.clear S G x) * Avoidance.bit (Avoidance.msum d x ≤ p-v)
  have ha : Avoidance.avg p bad ≤ (deficit S N p η σ r/v)*Avoidance.prob p S G r := by
    have h := Avoidance.lower_tail (v := v) hp hp' hr S G N hn he d hd h1 hm hs hs'
    have h' : Avoidance.avg p bad ≤
        (deficit S N p η σ r * Avoidance.prob p S G r)/v := by
      apply (le_div_iff₀ hv).2
      simpa [bad, deficit, mul_comm] using h
    rw [div_mul_eq_mul_div]
    exact h'
  have hc : Avoidance.avg p (good (r := r) d S G p v) + Avoidance.avg p bad =
      Avoidance.prob p S G r := by
    unfold Avoidance.prob Avoidance.avg
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold good bad
    by_cases h : Avoidance.msum d x ≤ p-v
    · simp [Avoidance.bit, h, not_lt_of_ge h]
    · simp [Avoidance.bit, h, lt_of_not_ge h]
  rw [sub_mul, one_mul]
  linarith

/-- On a clear, good marking, any loss above the cutoff is a strict
    failure. Uses the variational tail; replace it via an explicit bridge
    if the actual oracle contract uses eigenvalue tail. -/
theorem strict_failure_of_cutoff (B : Matrix I I ℂ) (d : I → ℝ)
    (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i, d i = 1) (x : I → Avoidance.Label r)
    (s : I → Bool) {p v u t eps : ℝ} (heps : 0 ≤ eps)
    (hm : p-v < Avoidance.msum d x)
    (hgap : (1+eps)*(1-p+v) ≤ 1-u-t)
    (hlarge : 1-u-t < Capture.nuclear
      (Capture.gram d (Capture.MarkedWitness.label x) s-B)) :
    (1+eps)*Capture.MarkedWitness.rankTail r
      (Capture.gram d (Capture.MarkedWitness.label x) s) <
      Capture.nuclear (Capture.gram d (Capture.MarkedWitness.label x) s-B) := by
  have htail := Capture.MarkedWitness.rankTail_le d hd h1 s x
  rw [Capture.MarkedWitness.markedMass_eq_msum] at htail
  have hl : Capture.MarkedWitness.rankTail r
      (Capture.gram d (Capture.MarkedWitness.label x) s) ≤ 1-p+v := by
    linarith
  exact ((mul_le_mul_of_nonneg_left hl (by linarith)).trans hgap).trans_lt hlarge

end Paper10SingleTape
