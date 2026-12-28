module

public import RPC.Paper10Finite
public import RPC.Paper10SingleTape

@[expose] public section

noncomputable section
open Finset
open scoped ComplexOrder
namespace AdaptiveFinite
open AdaptiveTranscript AdaptiveCapture

variable {I : Type} [Fintype I] [DecidableEq I] {r : ℕ}

def altMatrix (d : I → ℝ) (x : I → Avoidance.Label r) (s : I → Bool) :
    Matrix I I ℂ :=
  Capture.gram d (labelMap x) s

/-- The abstract bad predicate will be the strict failure inequality for
the chosen spectral (or variational) tail; replay needs neither API. -/
def proxyFailure (d : I → ℝ) (x : I → Avoidance.Label r) (s : I → Bool)
    (ts : Trace I) (B : Matrix I I ℂ)
    (bad : Matrix I I ℂ → Matrix I I ℂ → Prop) : Prop :=
  Avoidance.clear (columnSet ts) (scalarEdges ts) x ∧ bad (altMatrix d x s) B

def actualFailure (d : I → ℝ) (x : I → Avoidance.Label r) (s : I → Bool)
    (step : Trace I → Action (Query I) (Option (Matrix I I ℂ)))
    (bad : Matrix I I ℂ → Matrix I I ℂ → Prop) : Prop :=
  ∃ ts : Trace I, ∃ B : Matrix I I ℂ,
    Valid step (oracle (altMatrix d x s)) ts [] (some B) ∧
      bad (altMatrix d x s) B

omit [Fintype I] in
/-- Pointwise actual issuing failure dominates the fixed-tape proxy.
In particular the SAME B is served on the clear event. -/
theorem proxy_le_actual (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (x : I → Avoidance.Label r) (s : I → Bool) (ts : Trace I) (B : Matrix I I ℂ)
    (step : Trace I → Action (Query I) (Option (Matrix I I ℂ)))
    (bad : Matrix I I ℂ → Matrix I I ℂ → Prop)
    (href : Valid step (oracle (diag d)) ts [] (some B)) :
    Avoidance.bit (proxyFailure d x s ts B bad) ≤
      Avoidance.bit (actualFailure d x s step bad) := by
  by_cases h : proxyFailure d x s ts B bad
  · have hf : actualFailure d x s step bad := by
      refine ⟨ts,B,?_,h.2⟩
      exact canonical_clear_replays step d hd x s href h.1
    rw [Avoidance.bit_yes h,Avoidance.bit_yes hf]
  · rw [Avoidance.bit_no h]
    exact Avoidance.bit_nn _

/-- Finite set T of issuing reference tapes, with nonnegative weights.
htape is the fixed-graph payoff bound for each independently frozen tape.
The conclusion extracts ONE common (x,s), not a different pair per tape.
No rank or budget assumption is needed here because all such obligations
belong to htape (the prior spectral/probability estimate). -/
theorem fixed_alternative {T : Type} [Fintype T]
    {p ρ L : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (d : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (hρ : ρ ≤ ∑ t,w t)
    (hL : 0 ≤ L)
    (step : T → Trace I → Action (Query I) (Option (Matrix I I ℂ)))
    (ts : T → Trace I) (B : T → Matrix I I ℂ)
    (bad : Matrix I I ℂ → Matrix I I ℂ → Prop)
    (href : ∀ t, Valid (step t) (oracle (diag d)) (ts t) [] (some (B t)))
    (htape : ∀ t, L ≤ Avoidance.avg p (fun x : I → Avoidance.Label r =>
      ∑ s : I → Bool, (Fintype.card (I → Bool) : ℝ)⁻¹ *
        Avoidance.bit (proxyFailure d x s (ts t) (B t) bad))) :
    ∃ x : I → Avoidance.Label r, ∃ s : I → Bool,
      ρ*L ≤ ∑ t,w t * Avoidance.bit (actualFailure d x s (step t) bad) := by
  obtain ⟨x,s,hpay⟩ := Paper10Finite.exists_color_and_sign hp hp' hr hL
    w hw hρ (fun t x s => Avoidance.bit (proxyFailure d x s (ts t) (B t) bad))
    htape
  refine ⟨x,s,hpay.trans ?_⟩
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (proxy_le_actual d hd x s (ts t) (B t) (step t) bad (href t)) (hw t)

/-- Exact bad-loss predicate to pass into fixed_alternative:
tau may be the variational rankTail, or the spectral tail once bridged. -/
def badRelative (tau : ℕ → Matrix I I ℂ → ℝ) (r : ℕ) (eps : ℝ)
    (A B : Matrix I I ℂ) : Prop :=
  (1+eps)*tau r A < Capture.nuclear (A-B)

/-- signAvg is the same finite uniform law used by exists_color_and_sign. -/
theorem signAvg_eq_sum (f : (I → Bool) → ℝ) :
    Paper10SingleTape.signAvg f =
      ∑ s : I → Bool, (Fintype.card (I → Bool) : ℝ)⁻¹ * f s := by
  unfold Paper10SingleTape.signAvg
  rw [div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl fun s _ => mul_comm _ _

/-- At a fixed good coloring the conditional sign cutoff gives lower bound
on the clear-and-failure proxy. No assumption on posterior colors. -/
theorem pointwise_good (d : I → ℝ) (ts : Trace I) (B : Matrix I I ℂ)
    (tau : ℕ → Matrix I I ℂ → ℝ) (x : I → Avoidance.Label r)
    {p v u t eps c : ℝ} (heps : 0 ≤ eps)
    (hgap : (1+eps)*(1-p+v) ≤ 1-u-t)
    (htail : ∀ s, tau r (altMatrix d x s) ≤ 1-Avoidance.msum d x)
    (hcut : Paper10SingleTape.signAvg (fun s => Avoidance.bit
      (Capture.nuclear (altMatrix d x s-B) ≤ 1-u-t)) ≤ c) :
    (1-c) * Paper10SingleTape.good (r := r) d (columnSet ts) (scalarEdges ts) p v x ≤
      Paper10SingleTape.signAvg (fun s =>
        Avoidance.bit (proxyFailure d x s ts B (badRelative tau r eps))) := by
  have hnn : 0 ≤ Paper10SingleTape.signAvg (fun s =>
      Avoidance.bit (proxyFailure d x s ts B (badRelative tau r eps))) := by
    unfold Paper10SingleTape.signAvg
    exact div_nonneg (sum_nonneg fun s _ => Avoidance.bit_nn _) (by positivity)
  by_cases hf : Avoidance.clear (columnSet ts) (scalarEdges ts) x
  · by_cases hm : p-v < Avoidance.msum d x
    · have hg : Paper10SingleTape.good (r := r) d (columnSet ts) (scalarEdges ts) p v x = 1 := by
        simp [Paper10SingleTape.good,Avoidance.bit_yes hf,Avoidance.bit_yes hm]
      rw [hg,mul_one]
      calc
        _ ≤ 1 - Paper10SingleTape.signAvg (fun s => Avoidance.bit
              (Capture.nuclear (altMatrix d x s-B) ≤ 1-u-t)) :=
          sub_le_sub_left hcut 1
        _ = Paper10SingleTape.signAvg (fun s => 1 - Avoidance.bit
              (Capture.nuclear (altMatrix d x s-B) ≤ 1-u-t)) :=
          (Paper10SingleTape.signAvg_compl _).symm
        _ ≤ _ := by
          apply Paper10SingleTape.signAvg_congr_le
          intro s
          by_cases hsmall : Capture.nuclear (altMatrix d x s-B) ≤ 1-u-t
          · rw [Avoidance.bit_yes hsmall,sub_self]
            exact Avoidance.bit_nn _
          · have ht : tau r (altMatrix d x s) ≤ 1-p+v := by
              linarith [htail s]
            have hb : badRelative tau r eps (altMatrix d x s) B := by
              unfold badRelative
              exact ((mul_le_mul_of_nonneg_left ht (by linarith)).trans hgap).trans_lt
                (lt_of_not_ge hsmall)
            have hproxy : proxyFailure d x s ts B (badRelative tau r eps) := ⟨hf,hb⟩
            rw [Avoidance.bit_no hsmall,Avoidance.bit_yes hproxy]
            norm_num
    · simpa [Paper10SingleTape.good,Avoidance.bit_no hm] using hnn
  · simpa [Paper10SingleTape.good,Avoidance.bit_no hf] using hnn

theorem relative_tape (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i,d i = 1)
    (ts : Trace I) (B : Matrix I I ℂ)
    (tau : ℕ → Matrix I I ℂ → ℝ)
    (htail : ∀ (x : I → Avoidance.Label r) (s : I → Bool), tau r (altMatrix d x s) ≤ 1-Avoidance.msum d x)
    (U : Finset I) (hrank : B.rank ≤ U.card)
    (q : ℝ) (hq : 0 ≤ q) (hi : ∀ i ∈ U,q ≤ d i) (ho : ∀ i ∉ U,d i ≤ q)
    (N : I → Finset I) (hn : ∀ i,i ∉ N i)
    (hne : ∀ i a b,(a,b) ∈ scalarEdges ts →
      (a=i → b ∈ N i) ∧ (b=i → a ∈ N i))
    {p η σ v t eps b c L : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (hη : 0 ≤ η) (he : ∀ i,d i ≤ η)
    (hs : 0 < σ) (hs' : σ^2 = p*(1-p)*η) (hv : 0 < v) (ht : 0 < t)
    (heps : 0 ≤ eps)
    (hgap : (1+eps)*(1-p+v) ≤ 1-(∑ i ∈ U,d i)-t)
    (hb : Paper10SingleTape.deficit (columnSet ts) N p η σ r/v ≤ b)
    (hb1 : b ≤ 1)
    (hc : (2*(η*(∑ i ∈ U,d i)))/(2*(η*(∑ i ∈ U,d i))+t^2) ≤ c)
    (hc1 : c ≤ 1)
    (hgraph : L ≤ (1-p)^(columnSet ts).card *
      (max 0 (1-Avoidance.rate p r))^(scalarEdges ts).length) :
    (1-b)*(1-c)*L ≤ Avoidance.avg p (fun x : I → Avoidance.Label r =>
      ∑ s : I → Bool, (Fintype.card (I → Bool) : ℝ)⁻¹ *
        Avoidance.bit (proxyFailure d x s ts B (badRelative tau r eps))) := by
  let S := columnSet ts
  let G := scalarEdges ts
  have hprob : L ≤ Avoidance.prob p S G r :=
    hgraph.trans (canonical_graph hp hp' hr ts)
  have hpn : 0 ≤ Avoidance.prob p S G r :=
    Avoidance.avg_nn hp.le hp'.le _ fun _ => Avoidance.bit_nn _
  have hgood0 := Paper10SingleTape.good_mass hp hp' hr S G N hn hne
    d hd h1 he hs hs' hv
  have hgood : (1-b)*Avoidance.prob p S G r ≤
      Avoidance.avg p (Paper10SingleTape.good (r := r) d S G p v) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hb 1) hpn).trans hgood0
  have hpoint (x : I → Avoidance.Label r) :
      (1-c)*Paper10SingleTape.good (r := r) d S G p v x ≤
      Paper10SingleTape.signAvg (fun s =>
        Avoidance.bit (proxyFailure d x s ts B (badRelative tau r eps))) := by
    have hnorm := Paper10SingleTape.normalized_cutoff B d hd h1 x U
      hrank q hq hi ho hη he ht
    have hcut : Paper10SingleTape.signAvg (fun s => Avoidance.bit
        (Capture.nuclear (altMatrix d x s-B) ≤ 1-(∑ i ∈ U,d i)-t)) ≤ c := by
      simpa [altMatrix,Paper10Finite.labels_agree] using hnorm.trans hc
    exact pointwise_good d ts B tau x heps hgap (htail x) hcut
  have hres := Paper10Finite.relative_one_tape S G
    (Paper10SingleTape.good (r := r) d S G p v)
    (fun x => Paper10SingleTape.signAvg (fun s =>
      Avoidance.bit (proxyFailure d x s ts B (badRelative tau r eps))))
    hp hp' hb1 hc1 hprob hgood hpoint
  simpa only [signAvg_eq_sum] using hres

theorem variational_tail (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i,d i = 1)
    (x : I → Avoidance.Label r) (s : I → Bool) :
    Capture.MarkedWitness.rankTail r (altMatrix d x s) ≤ 1-Avoidance.msum d x := by
  simpa [altMatrix,Paper10Finite.labels_agree,Capture.MarkedWitness.markedMass_eq_msum]
    using Capture.MarkedWitness.rankTail_le d hd h1 s x

/-- Spectral variant explicitly requires the bridge; do not conflate the
variational definition of rankTail with sorted eigenvalue tail. -/
theorem spectral_tail (tau : ℕ → Matrix I I ℂ → ℝ)
    (bridge : ∀ A : Matrix I I ℂ,A.PosSemidef →
      tau r A ≤ Capture.MarkedWitness.rankTail r A)
    (d : I → ℝ) (hd : ∀ i,0 ≤ d i) (h1 : ∑ i,d i = 1)
    (x : I → Avoidance.Label r) (s : I → Bool) :
    tau r (altMatrix d x s) ≤ 1-Avoidance.msum d x := by
  simpa [altMatrix,Paper10Finite.labels_agree,Capture.MarkedWitness.markedMass_eq_msum]
    using Capture.MarkedWitness.spectral_tail_of_bridge tau bridge d hd h1 s x

end AdaptiveFinite
