module

public import P10.ZeroPulse
public import P10.ZeroExchange

@[expose] public section

/-! Every dangerous support mask has an infinite real witness family.
For a top edge, simultaneous success on two couplings forces the output
projector to annihilate both endpoints. A single rank-one exchange then
strictly improves it. This strengthens a bound of r exceptional parameters
to one, with no appeal to pair eigenvalue formulas. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge
open scoped ComplexOrder
namespace P10.Zero
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : I → ℝ} {i j : I}

omit [Fintype I] in
theorem pulse_expansion (hd : ∀ i, 0 ≤ d i) (hne : i ≠ j) (t : ℝ) (l p : I) :
    pulse d i j t l p = diagR d l p +
      (if l=i then (if p=j then (edgeWeight d i j t : ℂ) else 0) else 0) +
      (if l=j then (if p=i then (edgeWeight d i j t : ℂ) else 0) else 0) := by
  by_cases hlp : l = p
  · subst p
    rw [pulse_diag hd]
    by_cases hli : l=i
    · subst l
      simp [diagR,hne]
    · simp [diagR,hli]
  rw [pulse_off d i j t hne l p hlp,diagR,Matrix.diagonal_apply_ne _ hlp,zero_add]
  by_cases hli : l=i
  · subst l
    simp [hne]
  by_cases hlj : l=j
  · subst l
    simp [hli]
  · simp [hli,hlj]

theorem pulse_action (hd : ∀ i, 0 ≤ d i) (hne : i ≠ j) (Q : Matrix I I ℂ) (t : ℝ) (l p : I) :
    (Q*pulse d i j t) l p = (Q*diagR d) l p +
      Q l i * (if p=j then (edgeWeight d i j t : ℂ) else 0) +
      Q l j * (if p=i then (edgeWeight d i j t : ℂ) else 0) := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [pulse_expansion hd hne,mul_add,sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi]
    · simp
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [hbj]
    · simp

theorem pulse_annihilate (hd : ∀ i, 0 ≤ d i) (hne : i ≠ j) (hi : 0 < d i) (hj : 0 < d j)
    (Q : Matrix I I ℂ) {s t : ℝ} (hst : s ≠ t)
    (he : Q*pulse d i j s = Q*pulse d i j t) :
    Q j j = 0 ∧ Q*pulse d i j s = Q*diagR d := by
  have hw : (edgeWeight d i j s : ℂ) ≠ edgeWeight d i j t := by
    intro hh
    have hpos := mul_pos (Real.sqrt_pos.mpr hi) (Real.sqrt_pos.mpr hj)
    exact hst (mul_right_cancel₀ hpos.ne' (Complex.ofReal_inj.mp hh))
  have hq (l : I) : Q l i = 0 ∧ Q l j = 0 := by
    have h₁ := congrArg (fun A : Matrix I I ℂ => A l j) he
    have h₂ := congrArg (fun A : Matrix I I ℂ => A l i) he
    simp only [pulse_action hd hne,hne,hne.symm,ite_true,ite_false,mul_zero,add_zero,add_right_inj]
      at h₁ h₂
    exact ⟨Classical.byContradiction fun hn => hw (mul_left_cancel₀ hn h₁),
      Classical.byContradiction fun hn => hw (mul_left_cancel₀ hn h₂)⟩
  refine ⟨(hq j).2,?_⟩
  ext l p
  rw [pulse_action hd hne,(hq l).1,(hq l).2,zero_mul,zero_mul,add_zero,add_zero]

variable {T : Finset I} {c : ℝ} {H : Mask I}

theorem top_hard (h : Top d T c) (ht : TopHit d T H) : Hard d T H := by
  obtain ⟨i,hi,j,hne,hpi,hpj,hedge⟩ := ht
  let F := fun m => pulse d i j (stepSize m)
  have hf (m : ℕ) : Input d (F m) ∧ IsReal (F m) ∧ Within (F m) H :=
    pulse_data h.nn hne hedge (step_range m).1 (step_range m).2
  refine ⟨F,hf,?_⟩
  intro B hr m l hm hl
  by_contra hml
  obtain ⟨Q,hq,hb⟩ := range_exists B hr
  have h₁ := (success_structure _ _ _ (hf m).1.psd hq hb hm).1
  have h₂ := (success_structure _ _ _ (hf l).1.psd hq hb hl).1
  obtain ⟨hjj,hdiag⟩ := pulse_annihilate h.nn hne hpi hpj Q
    (step_inj.ne hml) (h₁.trans h₂.symm)
  obtain ⟨S,hsi,hsj,hsc,hbound⟩ := avoiding_coordinates h hq hi hne hjj
  have hz (a : I) (ha : a ∈ S) : pairVec d i j (stepSize m) a = 0 := by
    have hai : a ≠ i := fun he => hsi (he ▸ ha)
    have haj : a ≠ j := fun he => hsj (he ▸ ha)
    simp [pairVec,hai,haj]
  obtain ⟨P,hp,hgain⟩ := gain_proj (hf m).1 S hz
    (pulse_high h.nn hne hpj (step_range m).1 (step_range m).2) hsc
  have hdom := success_dominates (hf m).1.psd hq hb hm hp
  have hd : Q * F m = Q*diagR d := hdiag
  rw [hd] at hdom
  exact hgain.not_ge (hdom.trans hbound)

/-- For both real and complex inputs, exactly these masks support
an arbitrarily large family defeating any fixed output except once. -/
theorem hard_iff (h : Top d T c) : Hard d T H ↔ Dangerous d T c H := by
  constructor
  · rintro ⟨F,hF,hs⟩
    by_contra hn
    have hw (m : ℕ) := keep_success h (hF m).1 (hF m).2.2 hn
    exact (show (0:ℕ) ≠ 1 by decide) (hs _ (keep_rank d T) 0 1 (hw 0) (hw 1))
  · rintro (ht | hr)
    · exact top_hard h ht
    · exact residual_hard h hr

theorem dangerous_iff_failing (h : Top d T c) : Dangerous d T c H ↔
    ∃ A : Matrix I I ℂ, Input d A ∧ IsReal A ∧ Within A H ∧ ¬Success T.card A (keep d T) := by
  constructor
  · intro hd
    obtain ⟨F,hF,hs⟩ := (hard_iff h).mpr hd
    by_cases h₀ : Success T.card (F 0) (keep d T)
    · exact ⟨F 1,(hF 1).1,(hF 1).2.1,(hF 1).2.2,fun h₁ =>
        (show (0:ℕ) ≠ 1 by decide) (hs _ (keep_rank d T) 0 1 h₀ h₁)⟩
    · exact ⟨F 0,(hF 0).1,(hF 0).2.1,(hF 0).2.2,h₀⟩
  · rintro ⟨A,hA,_,hsub,hbad⟩
    exact Classical.byContradiction fun hn => hbad (keep_success h hA hsub hn)

end P10.Zero
#print axioms P10.Zero.top_hard
#print axioms P10.Zero.hard_iff
#print axioms P10.Zero.dangerous_iff_failing
