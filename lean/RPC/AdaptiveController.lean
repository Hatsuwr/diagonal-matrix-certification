module

public import RPC.AdaptiveBudget

@[expose] public section

noncomputable section
open Finset
open AdaptiveTranscript AdaptiveCapture AdaptiveFinite AdaptiveBudget
namespace AdaptiveController

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T]

abbrev Controller (T I : Type) := T → Trace I →
  Action (Query I) (Option (Matrix I I ℂ))

def referenceIssue (d : I → ℝ) (step : Controller T I) (a : T) : Prop :=
  ∃ ts : Trace I, ∃ B : Matrix I I ℂ,
    Valid (step a) (oracle (diag d)) ts [] (some B)

/-- Restriction of the actual tape weights to the reference issuance event. -/
def issueWeight (d : I → ℝ) (step : Controller T I) (w : T → ℝ) (a : T) : ℝ := by
  classical
  exact if referenceIssue d step a then w a else 0

def referenceTrace (d : I → ℝ) (step : Controller T I) (a : T) : Trace I := by
  classical
  exact if h : referenceIssue d step a then Classical.choose h else []

def referenceOutput (d : I → ℝ) (step : Controller T I) (a : T) : Matrix I I ℂ := by
  classical
  exact if h : referenceIssue d step a then
    Classical.choose (Classical.choose_spec h) else 0

omit [Fintype I] [Fintype T] in
theorem reference_valid (d : I → ℝ) (step : Controller T I) (a : T)
    (h : referenceIssue d step a) :
    Valid (step a) (oracle (diag d)) (referenceTrace d step a) []
      (some (referenceOutput d step a)) := by
  classical
  unfold referenceTrace referenceOutput
  simp only [dite_eq_left h]
  exact Classical.choose_spec (Classical.choose_spec h)

def massException (p η σ v : ℝ) (k e r : ℕ) : ℝ :=
  (σ+η*((k:ℝ)*p+2*(e:ℝ)*(p^2/r)))/v

def signException (η u t : ℝ) : ℝ :=
  (2*(η*u))/(2*(η*u)+t^2)

def graphLower (p : ℝ) (k e r : ℕ) : ℝ :=
  (1-p)^k * (max 0 (1-Avoidance.rate p r))^e

def factor (p η σ v t u : ℝ) (k e r : ℕ) : ℝ :=
  max 0 (1-massException p η σ v k e r) *
    (1-signException η u t) * graphLower p k e r

theorem signException_le_one {η u t : ℝ} (hη : 0 ≤ η) (hu : 0 ≤ u)
    (ht : 0 < t) : signException η u t ≤ 1 := by
  have hv : 0 ≤ 2*(η*u) := by positivity
  have hn : 0 < 2*(η*u)+t^2 := by positivity
  unfold signException
  apply (div_le_iff₀ hn).2
  linarith [sq_nonneg t]

theorem graphLower_nonneg {p : ℝ} (hp' : p ≤ 1) (k e r : ℕ) :
    0 ≤ graphLower p k e r := by
  unfold graphLower
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp') k)
    (pow_nonneg (le_max_left _ _) e)

theorem factor_nonneg {p η σ v t u : ℝ} (hp' : p ≤ 1) (hη : 0 ≤ η)
    (hu : 0 ≤ u) (ht : 0 < t) (k e r : ℕ) :
    0 ≤ factor p η σ v t u k e r := by
  unfold factor
  exact mul_nonneg (mul_nonneg (le_max_left _ _)
    (sub_nonneg.mpr (signException_le_one hη hu ht)))
    (graphLower_nonneg hp' k e r)

/-- No separate b≤1/c≤1 inputs, graph constants, neighbor sets or rank-mass
defect bounds. The factor automatically clips the trivial bad-mass branch.
The caller supplies actual trace query action counts and output rank on
reference issuance, the shared top-mass certificate U, tail bound, d,
and numerical gap. The chain of lemmas is valid for each fixed w-independent
alternative law indexed by one common coloring and one common sign vector. -/
theorem budgeted_proxy_bound
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i,d i = 1)
    (ts : Trace I) (B : Matrix I I ℂ)
    {r k e : ℕ} (hcolumns : columnCalls ts ≤ k) (hentries : entryCalls ts ≤ e)
    (tau : ℕ → Matrix I I ℂ → ℝ)
    (htail : ∀ (x : I → Avoidance.Label r) (s : I → Bool),
      tau r (altMatrix d x s) ≤ 1-Avoidance.msum d x)
    (U : Finset I) (hrank : B.rank ≤ U.card)
    (q : ℝ) (hq : 0 ≤ q) (hi : ∀ i ∈ U,q ≤ d i) (ho : ∀ i ∉ U,d i ≤ q)
    {p η σ v t eps : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (hη : 0 ≤ η) (he : ∀ i,d i ≤ η)
    (hs : 0 < σ) (hs' : σ^2 = p*(1-p)*η) (hv : 0 < v) (ht : 0 < t)
    (heps : 0 ≤ eps)
    (hgap : (1+eps)*(1-p+v) ≤ 1-(∑ i ∈ U,d i)-t) :
    factor p η σ v t (∑ i ∈ U,d i) k e r ≤
      Avoidance.avg p (fun x : I → Avoidance.Label r =>
        ∑ s : I → Bool, (Fintype.card (I → Bool) : ℝ)⁻¹ *
          Avoidance.bit (proxyFailure d x s ts B (badRelative tau r eps))) := by
  have hu : 0 ≤ ∑ i ∈ U,d i := sum_nonneg fun i _ => hd i
  by_cases hb : massException p η σ v k e r ≤ 1
  · unfold factor
    rw [max_eq_right (sub_nonneg.mpr hb)]
    exact relative_tape_budget d hd h1 ts B hcolumns hentries tau htail
      U hrank q hq hi ho hp hp' hr hη he hs hs' hv ht heps hgap
      (by exact le_rfl) hb (by exact le_rfl) (signException_le_one hη hu ht)
  · have hz : factor p η σ v t (∑ i ∈ U,d i) k e r = 0 := by
      unfold factor
      rw [max_eq_left (by linarith),zero_mul,zero_mul]
    rw [hz]
    exact Avoidance.avg_nn hp.le hp'.le _ fun x =>
      sum_nonneg fun s _ => mul_nonneg (by positivity) (Avoidance.bit_nn _)

/-- Constant pay on a zero-weight, nonissuing tape allows us to use the
existing uniform average theorem without demanding a terminating transcript
from an arbitrary tape. This is not a statement about its actual loss. -/
theorem avg_sign_constant {r : ℕ} (p : ℝ) (hr : 0 < r) (a : ℝ) :
    Avoidance.avg p (fun _ : I → Avoidance.Label r =>
      ∑ _ : I → Bool, (Fintype.card (I → Bool) : ℝ)⁻¹*a) = a := by
  have : Nonempty (I → Bool) := ⟨fun _ => false⟩
  have hc : 0 < (Fintype.card (I → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (I → Bool))
  have hsign : (∑ _ : I → Bool, (Fintype.card (I → Bool) : ℝ)⁻¹*a) = a := by
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ (ne_of_gt hc),one_mul]
  simp only [hsign]
  unfold Avoidance.avg
  rw [← Finset.sum_mul]
  have hmass : (∑ x : I → Avoidance.Label r, Avoidance.mass p x) = 1 := by
    simpa [Avoidance.avg] using Avoidance.total (V := I) hr p
  rw [hmass,one_mul]

/-- Complete finite-tape relative-risk result. w need only be nonnegative for
the inequality; if it is an actual tape probability law, ∑ w=1 gives its
probability interpretation. ρ is bounded by the issuing reference mass,
not by a post-match conditional measure. Nonissuing tapes may diverge.
Output ranks and query budgets are required only on TERMINATING issuing
reference traces of the actual controller. -/
theorem finite_controller_relative
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i,d i = 1)
    (step : Controller T I) (w : T → ℝ) (hw : ∀ a,0 ≤ w a)
    {ρ : ℝ} (hρ : ρ ≤ ∑ a,issueWeight d step w a)
    {r k e : ℕ} (U : Finset I)
    (hcontroller : ∀ (a : T) (ts : Trace I) (B : Matrix I I ℂ),
      Valid (step a) (oracle (diag d)) ts [] (some B) →
      columnCalls ts ≤ k ∧ entryCalls ts ≤ e ∧ B.rank ≤ U.card)
    (tau : ℕ → Matrix I I ℂ → ℝ)
    (htail : ∀ (x : I → Avoidance.Label r) (s : I → Bool),
      tau r (altMatrix d x s) ≤ 1-Avoidance.msum d x)
    (q : ℝ) (hq : 0 ≤ q) (hi : ∀ i ∈ U,q ≤ d i) (ho : ∀ i ∉ U,d i ≤ q)
    {p η σ v t eps : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (hη : 0 ≤ η) (he : ∀ i,d i ≤ η)
    (hs : 0 < σ) (hs' : σ^2 = p*(1-p)*η) (hv : 0 < v) (ht : 0 < t)
    (heps : 0 ≤ eps)
    (hgap : (1+eps)*(1-p+v) ≤ 1-(∑ i ∈ U,d i)-t) :
    ∃ (x : I → Avoidance.Label r) (s : I → Bool),
      ρ * factor p η σ v t (∑ i ∈ U,d i) k e r ≤
        ∑ a, w a * Avoidance.bit (actualFailure d x s (step a) (badRelative tau r eps)) := by
  classical
  let L := factor p η σ v t (∑ i ∈ U,d i) k e r
  have hu : 0 ≤ ∑ i ∈ U,d i := sum_nonneg fun i _ => hd i
  have hL : 0 ≤ L := factor_nonneg hp'.le hη hu ht k e r
  let pay (a : T) (x : I → Avoidance.Label r) (s : I → Bool) : ℝ :=
    if referenceIssue d step a then
      Avoidance.bit (proxyFailure d x s (referenceTrace d step a)
        (referenceOutput d step a) (badRelative tau r eps)) else L
  have hwi (a : T) : 0 ≤ issueWeight d step w a := by
    unfold issueWeight
    split
    · exact hw a
    · exact le_rfl
  have htape (a : T) : L ≤ Avoidance.avg p (fun x : I → Avoidance.Label r =>
      ∑ s : I → Bool, (Fintype.card (I → Bool) : ℝ)⁻¹*pay a x s) := by
    by_cases ha : referenceIssue d step a
    · have href := reference_valid d step a ha
      obtain ⟨hcols,hentries,hrank⟩ := hcontroller a _ _ href
      simpa [pay,ha,L] using budgeted_proxy_bound d hd h1
        (referenceTrace d step a) (referenceOutput d step a)
        hcols hentries tau htail U hrank q hq hi ho hp hp' hr hη he hs hs' hv ht heps hgap
    · simp only [pay,ha,ite_false]
      rw [avg_sign_constant (I := I) p hr L]
  obtain ⟨x,s,hpay⟩ := Paper10Finite.exists_color_and_sign hp hp' hr hL
    (issueWeight d step w) hwi hρ pay htape
  refine ⟨x,s,hpay.trans ?_⟩
  apply sum_le_sum
  intro a _
  by_cases ha : referenceIssue d step a
  · simp only [issueWeight,pay,ha,ite_true]
    exact mul_le_mul_of_nonneg_left (proxy_le_actual d hd x s
      (referenceTrace d step a) (referenceOutput d step a) (step a)
      (badRelative tau r eps) (reference_valid d step a ha)) (hw a)
  · simp only [issueWeight,pay,ha,ite_false,zero_mul]
    exact mul_nonneg (hw a) (Avoidance.bit_nn _)

/- The trace-one diffuse diagonal forces η>0; σ is not an independent
caller premise. This discharges hη,hs,hs' in the public convenience theorem. -/
omit [DecidableEq I] in
theorem eta_strict (d : I → ℝ) (hd : ∀ i,0 ≤ d i) (h1 : ∑ i,d i=1)
    {η : ℝ} (he : ∀ i,d i ≤ η) : 0 < η := by
  by_contra hn
  have hn' : η ≤ 0 := le_of_not_gt hn
  have hz (i : I) : d i = 0 := le_antisymm ((he i).trans hn') (hd i)
  simp [hz] at h1

/-- The final lower bound can use σ=sqrt(p(1-p)η) canonically, with no
extra variance-root/nonnegativity premise. The variational tail witness
supplies htail via AdaptiveFinite.variational_tail; spectral mode uses the
explicit bridge. -/
theorem finite_controller_autoSigma
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i,d i = 1)
    (step : Controller T I) (w : T → ℝ) (hw : ∀ a,0 ≤ w a)
    {ρ : ℝ} (hρ : ρ ≤ ∑ a,issueWeight d step w a)
    {r k e : ℕ} (U : Finset I)
    (hcontroller : ∀ (a : T) (ts : Trace I) (B : Matrix I I ℂ),
      Valid (step a) (oracle (diag d)) ts [] (some B) →
      columnCalls ts ≤ k ∧ entryCalls ts ≤ e ∧ B.rank ≤ U.card)
    (tau : ℕ → Matrix I I ℂ → ℝ)
    (htail : ∀ (x : I → Avoidance.Label r) (s : I → Bool),
      tau r (altMatrix d x s) ≤ 1-Avoidance.msum d x)
    (q : ℝ) (hq : 0 ≤ q) (hi : ∀ i ∈ U,q ≤ d i) (ho : ∀ i ∉ U,d i ≤ q)
    {p η v t eps : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (he : ∀ i,d i ≤ η)
    (hv : 0 < v) (ht : 0 < t) (heps : 0 ≤ eps)
    (hgap : (1+eps)*(1-p+v) ≤ 1-(∑ i ∈ U,d i)-t) :
    ∃ (x : I → Avoidance.Label r) (s : I → Bool),
      ρ * factor p η (Real.sqrt (p*(1-p)*η)) v t (∑ i ∈ U,d i) k e r ≤
        ∑ a, w a * Avoidance.bit (actualFailure d x s (step a) (badRelative tau r eps)) := by
  have hη : 0 < η := eta_strict d hd h1 he
  have hprod : 0 < p*(1-p)*η := mul_pos (mul_pos hp (sub_pos.mpr hp')) hη
  exact finite_controller_relative d hd h1 step w hw hρ U hcontroller tau htail q hq hi ho
    hp hp' hr hη.le he (Real.sqrt_pos.2 hprod) (Real.sq_sqrt hprod.le) hv ht heps hgap

end AdaptiveController
