module

public import P10.GlobalGame

@[expose] public section

/-! The actual adaptive process. A full tape fixes the controller,
including its terminal output and all internal randomness. Lower bounds
need budget validity only on issuing reference transcripts. The upper
policy constructed later terminates and is budget-valid on every input. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open AdaptiveTranscript AdaptiveCapture AdaptiveBudget AdaptiveController
open scoped Classical ComplexOrder
namespace P10.Global

variable {I Ω : Type} [Fintype I] [DecidableEq I]

def Sound (d : I → ℝ) (step : Controller Ω I) (k e r : ℕ) : Prop :=
  ∀ (ω : Ω) (A : Matrix I I ℂ), Input d A →
    ∀ (ts : Trace I) (o : Option (Matrix I I ℂ)), Valid (step ω) (oracle A) ts [] o →
      columnCalls ts ≤ k ∧ entryCalls ts ≤ e ∧ ∀ B, o = some B → B.rank ≤ r

def Terminates (step : Controller Ω I) : Prop :=
  ∀ (ω : Ω) (A : Matrix I I ℂ), ∃ ts o, Valid (step ω) (oracle A) ts [] o

def RefBound (d : I → ℝ) (step : Controller Ω I) (k e r : ℕ) : Prop :=
  ∀ (ω : Ω) (ts : Trace I) (B : Matrix I I ℂ),
    Valid (step ω) (oracle (AdaptiveCapture.diag d)) ts [] (some B) →
    columnCalls ts ≤ k ∧ entryCalls ts ≤ e ∧ B.rank ≤ r

def Failure (step : Controller Ω I) (r : ℕ) (A : Matrix I I ℂ) (ω : Ω) : Prop :=
  ∃ (ts : Trace I) (B : Matrix I I ℂ), Valid (step ω) (oracle A) ts [] (some B) ∧
    ¬Success r A B

def Contract (d : I → ℝ) (step : Controller Ω I) (r : ℕ) (correct : Prop) (ω : Ω) : Prop :=
  referenceIssue d step ω ∧
    (correct → Success r (diagR d) (referenceOutput d step ω))

def refPlan (d : I → ℝ) (step : Controller Ω I) (k e : ℕ) (ω : Ω) :=
  ofTrace (referenceTrace d step ω) k e

def Replay (d : I → ℝ) (step : Controller Ω I) (k e : ℕ) (H : Mask I) (ω : Ω) : Prop :=
  referenceIssue d step ω ∧ Miss (refPlan d step k e ω) H

def risk [Fintype Ω] (w : Ω → ℝ) (step : Controller Ω I) (r : ℕ) (A : Matrix I I ℂ) :=
  mass w (Failure step r A)

variable {d : I → ℝ} {T : Finset I} {c : ℝ} {H : Mask I}
    {step : Controller Ω I} {k e r : ℕ}

omit [Fintype I] in
theorem ref_eq (d : I → ℝ) : (diagR d : I → I → ℂ) = AdaptiveCapture.diag d := by
  funext i j
  by_cases h : i = j <;> simp [diagR,AdaptiveCapture.diag,h]

theorem Sound.ref (h : Top d T c) (hs : Sound d step k e r) : RefBound d step k e r := by
  intro ω ts B hv
  rw [← ref_eq d] at hv
  obtain ⟨hk,he,hb⟩ := hs ω (diagR d) (reference h) ts _ hv
  exact ⟨hk,he,hb B rfl⟩

theorem ref_fails (hs : RefBound d step k e r) {A : Matrix I I ℂ}
    (hA : Input d A) (hsub : Within A H) (ω : Ω) (hm : Replay d step k e H ω)
    (hbad : ¬Success r A (referenceOutput d step ω)) : Failure step r A ω := by
  obtain ⟨hk,he,_⟩ := hs ω _ _ (reference_valid d step ω hm.1)
  exact ⟨_,_,identical_replay hA hsub step ω hm.1 ⟨hk,he⟩ hm.2,hbad⟩

/-- A pointwise exceptional-set bound without a finiteness assumption
on the tape space. It also applies to reference-incorrect issuances. -/
theorem replay_except_one (h : Top d T c) (hd : Dangerous d T c H)
    (hs : RefBound d step k e T.card) :
    ∃ F : ℕ → Matrix I I ℂ, (∀ m, Input d (F m) ∧ IsReal (F m) ∧ Within (F m) H) ∧
      ∀ ω, Replay d step k e H ω → ∀ m l,
        ¬Failure step T.card (F m) ω → ¬Failure step T.card (F l) ω → m = l := by
  obtain ⟨F,hF,hout⟩ := (hard_iff h).mpr hd
  refine ⟨F,hF,?_⟩
  intro ω hm m l hm' hl'
  have hr := (hs ω _ _ (reference_valid d step ω hm.1)).2.2
  exact hout _ hr m l
    (Classical.byContradiction fun hf => hm'
      (ref_fails hs (hF m).1 (hF m).2.2 ω hm hf))
    (Classical.byContradiction fun hf => hl'
      (ref_fails hs (hF l).1 (hF l).2.2 ω hm hf))

theorem mask_lower [Fintype Ω] (h : Top d T c) (hd : Dangerous d T c H)
    (hs : RefBound d step k e T.card) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) :
    ∃ A : Matrix I I ℂ, Input d A ∧ IsReal A ∧ Within A H ∧
      mass w (Replay d step k e H) ≤ risk w step T.card A := by
  obtain ⟨A,hA,hre,hsub,hbad⟩ := finite_hard h hd (referenceOutput d step)
  refine ⟨A,hA,hre,hsub,mass_mono hw ?_⟩
  intro ω hm
  have hr := (hs ω _ _ (reference_valid d step ω hm.1)).2.2
  exact ref_fails hs hA hsub ω hm (hbad ω hr)

end P10.Global
#print axioms P10.Global.replay_except_one
#print axioms P10.Global.mask_lower
