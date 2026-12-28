module

public import RPC.MarkedWitness
public import RPC.AdaptiveCapture

@[expose] public section

open Finset
noncomputable section

namespace Paper10Finite

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {r : ℕ}

/- Equality is definitional on the supplied, unmodified source files. -/
omit [Fintype I] [DecidableEq I] in
theorem labels_agree (x : I → Avoidance.Label r) :
    Capture.MarkedWitness.label x = AdaptiveCapture.labelMap x := rfl

/-- Given a uniform lower bound on the conditional weighted payoff for each
    fixed tape, choose ONE color assignment and ONE sign vector for every tape.
    pay is the actual issue-and-fail indicator, or a pointwise lower bound. -/
theorem exists_color_and_sign {p ρ L : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (hL : 0 ≤ L) (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (hρ : ρ ≤ ∑ t, w t)
    (pay : T → (I → Avoidance.Label r) → (I → Bool) → ℝ)
    (htape : ∀ t, L ≤ Avoidance.avg p (fun x =>
      ∑ s : I → Bool, (Fintype.card (I → Bool) : ℝ)⁻¹ * pay t x s)) :
    ∃ x s, ρ * L ≤ ∑ t, w t * pay t x s := by
  let a : ℝ := (Fintype.card (I → Bool) : ℝ)⁻¹
  have hc : 0 < (Fintype.card (I → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I → Bool))
  have ha : 0 < a := inv_pos.mpr hc
  have hsum : (∑ _ : I → Bool, a) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hc)
  let value := fun (x : I → Avoidance.Label r) (s : I → Bool) =>
    ∑ t, w t * pay t x s
  let F := fun x => ∑ s : I → Bool, a * value x s
  have hsignswap (x : I → Avoidance.Label r) :
      F x = ∑ t, w t * (∑ s : I → Bool, a * pay t x s) := by
    unfold F value
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun s _ => by ac_rfl
  have hcolorswap : Avoidance.avg p F =
      ∑ t, w t * Avoidance.avg p (fun x =>
        ∑ s : I → Bool, a * pay t x s) := by
    unfold Avoidance.avg
    simp only [hsignswap, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun x _ => by ac_rfl
  have havg : ρ * L ≤ Avoidance.avg p F := by
    rw [hcolorswap]
    apply le_trans (mul_le_mul_of_nonneg_right hρ hL)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (htape t) (hw t)
  have hmass (x : I → Avoidance.Label r) : 0 < Avoidance.mass p x := by
    unfold Avoidance.mass
    apply Finset.prod_pos
    intro i _
    cases h : x i with
    | none => simpa [h, Avoidance.law] using sub_pos.mpr hp'
    | some j => simpa [h, Avoidance.law] using
        (div_pos hp (by exact_mod_cast hr) : 0 < p / (r : ℝ))
  have htotal : (∑ x : I → Avoidance.Label r, Avoidance.mass p x) = 1 := by
    simpa [Avoidance.avg] using Avoidance.total (V := I) hr p
  by_contra hn
  have hf (x : I → Avoidance.Label r) : F x < ρ * L := by
    calc
      F x < ∑ _ : I → Bool, a * (ρ*L) := by
        unfold F
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro s _
        exact mul_lt_mul_of_pos_left
          (lt_of_not_ge (fun h => hn ⟨x,s,h⟩)) ha
      _ = ρ * L := by rw [← Finset.sum_mul, hsum, one_mul]
  apply havg.not_gt
  calc
    Avoidance.avg p F < ∑ x : I → Avoidance.Label r, Avoidance.mass p x * (ρ*L) := by
      unfold Avoidance.avg
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro x _
      exact mul_lt_mul_of_pos_left (hf x) (hmass x)
    _ = ρ*L := by rw [← Finset.sum_mul, htotal, one_mul]

/-- Compose graph lower bound, relative low-mass estimate, and uniform
    conditional sign failure estimate. No independence after conditioning
    on colors is asserted here; the sign hypothesis is already conditional. -/
theorem relative_one_tape {p b c L : ℝ}
    (S : Finset I) (G : List (I × I)) (good g : (I → Avoidance.Label r) → ℝ)
    (hp : 0 < p) (hp' : p < 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hgraph : L ≤ Avoidance.prob p S G r)
    (hgood : (1-b) * Avoidance.prob p S G r ≤ Avoidance.avg p good)
    (hpoint : ∀ x, (1-c) * good x ≤ g x) :
    (1-b)*(1-c)*L ≤ Avoidance.avg p g := by
  have hb' : 0 ≤ 1-b := sub_nonneg.mpr hb
  have hc' : 0 ≤ 1-c := sub_nonneg.mpr hc
  have hmono : (1-c)*Avoidance.avg p good ≤ Avoidance.avg p g := by
    unfold Avoidance.avg
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have hx : 0 ≤ Avoidance.mass p x := by
      unfold Avoidance.mass
      exact Finset.prod_nonneg fun i _ => Avoidance.law_nn hp.le hp'.le (x i)
    calc
      _ = Avoidance.mass p x * ((1-c)*good x) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpoint x) hx
  calc
    _ = (1-c)*((1-b)*L) := by ac_rfl
    _ ≤ (1-c)*((1-b)*Avoidance.prob p S G r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgraph hb') hc'
    _ ≤ (1-c)*Avoidance.avg p good := mul_le_mul_of_nonneg_left hgood hc'
    _ ≤ _ := hmono

end Paper10Finite
