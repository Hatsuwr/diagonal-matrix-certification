module

public import P10.GameController

@[expose] public section

/-! Realization of any compact-action distribution by a terminating query
policy. It runs a fixed schedule, observes the actual ordered replies, and
issues the actual stored matrix iff all answers agree with the reference. -/
noncomputable section
open Matrix Finset MeasureTheory
open Capture Capture.TraceNormBridge UpperUnreadMatrix P10.Zero P10.Global
open AdaptiveTranscript AdaptiveCapture AdaptiveBudget AdaptiveController
open scoped ENNReal ComplexOrder Classical
namespace P10.Game
set_option maxHeartbeats 600000
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℝ} {k e l r : ℕ}
    {ε : ℝ} {correct : Prop}

abbrev Tape (d : I → ℝ) (k e l r : ℕ) (ε : ℝ) (correct : Prop) :=
  (Play d k e l r ε correct) ⊕ Unit

def implement (d : I → ℝ) (k e l r : ℕ) (ε : ℝ) (correct : Prop) :
    Controller (Tape d k e l r ε correct) I
  | .inl p => script d p.2.val (schedule p.1.plan)
  | .inr _ => fun _ => .stop none

theorem silent (A : I → I → ℂ) (u : Unit) :
    Valid (implement d k e l r ε correct (.inr u)) (oracle A) [] [] none := rfl

theorem terminates (d : I → ℝ) (k e l r : ℕ) (ε : ℝ) (correct : Prop) :
    Terminates (implement d k e l r ε correct) := by
  rintro (p|u) A
  · exact ⟨_,_,run d A p.2.val (schedule p.1.plan)⟩
  · exact ⟨_,_,silent A u⟩

theorem sound (d : I → ℝ) (k e l r : ℕ) (ε : ℝ) (correct : Prop) :
    Sound d (implement d k e l r ε correct) k e l := by
  rintro (p|u) A _ ts o hv
  · obtain ⟨rfl,rfl⟩ := valid_unique _ _ hv (run d A p.2.val (schedule p.1.plan))
    have hb := schedule_budget A p.1.plan
    refine ⟨hb.1,hb.2,?_⟩
    intro B ho
    unfold result at ho
    split at ho
    · cases ho
      exact p.2.property.1.1
    · contradiction
  · obtain ⟨rfl,rfl⟩ := valid_unique _ _ hv (silent A u)
    exact ⟨Nat.zero_le _,Nat.zero_le _,fun B h => by contradiction⟩

theorem reference_set (d : I → ℝ) (k e l r : ℕ) (ε : ℝ) (correct : Prop) :
    issues d (implement d k e l r ε correct) r ε correct =
      Sum.inl '' (Set.univ : Set (Play d k e l r ε correct)) := by
  ext ω
  rcases ω with (p|u)
  · have hv := run_ref d p.2.val (schedule p.1.plan)
    have hi : referenceIssue d (implement d k e l r ε correct) (.inl p) := ⟨_,_,hv⟩
    refine iff_of_true ⟨hi,?_⟩ ⟨p,Set.mem_univ _,rfl⟩
    intro hc
    have he := (valid_unique _ _ (reference_valid d _ _ hi) hv).2
    rw [Option.some.inj he]
    exact p.2.property.2 hc
  · constructor
    · rintro ⟨⟨ts,B,hv⟩,_⟩
      cases (valid_unique _ _ hv (silent (d:=d) (k:=k) (e:=e) (l:=l) (r:=r)
        (ε:=ε) (correct:=correct) (AdaptiveCapture.diag d) u)).2
    · rintro ⟨_,_,h⟩
      contradiction

theorem failure_set {A : Matrix I I ℂ} (hA : Input d A) :
    fails (implement d k e l r ε correct) r ε A =
      Sum.inl '' (bad A : Set (Play d k e l r ε correct)) := by
  ext ω
  rcases ω with (p|u)
  · have hv := run d A p.2.val (schedule p.1.plan)
    constructor
    · rintro ⟨ts,B,ht,hbad⟩
      have he := (valid_unique _ _ ht hv).2
      unfold result at he
      split at he
      · cases he
        exact ⟨p,⟨(agrees_iff hA _).mp ‹_›,hbad⟩,rfl⟩
      · contradiction
    · rintro ⟨p',⟨hm,hbad⟩,he⟩
      obtain rfl := Sum.inl.inj he
      have hg := (agrees_iff hA _).mpr hm
      rw [result,ite_eq_left hg] at hv
      exact ⟨_,_,hv,hbad⟩
  · constructor
    · rintro ⟨ts,B,hv,_⟩
      cases (valid_unique _ _ hv (silent (d:=d) (k:=k) (e:=e) (l:=l) (r:=r)
        (ε:=ε) (correct:=correct) A u)).2
    · rintro ⟨_,_,h⟩
      contradiction

#print axioms sound
#print axioms reference_set
#print axioms failure_set
end P10.Game
