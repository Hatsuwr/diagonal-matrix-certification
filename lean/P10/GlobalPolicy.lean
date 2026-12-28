module

public import P10.GlobalScript

@[expose] public section

/-! Total, nonadaptive finite control for any plan distribution. The
controller always spends the whole selected schedule, then either issues
the clean answer or abstains. An extra tape abstains before asking. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge UpperUnreadMatrix P10.Zero
open AdaptiveTranscript AdaptiveCapture AdaptiveBudget AdaptiveController
open scoped Classical ComplexOrder
namespace P10.Global

variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℝ} {T : Finset I} {c : ℝ}
    {k e : ℕ} {A : Matrix I I ℂ}

theorem agrees_iff (hA : Input d A) (p : Plan I k e) :
    agrees d A (schedule p) ↔ Miss p (unorderedHits A) := by
  refine ⟨miss_of_agree hA p,?_⟩
  intro hm q hq
  apply (oracle_eq_iff _ _ _).mpr
  intro i j hread
  by_cases hij : i=j
  · subst j
    simp [hA.diag,AdaptiveCapture.diag]
  rw [AdaptiveCapture.diag,ite_eq_right hij]
  by_contra hn
  obtain ⟨hc,he⟩ := hm i j hij (within_support A i j hij hn)
  rcases List.mem_append.mp hq with hcol | hent
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hcol
    change j = b at hread
    subst b
    exact hc (mem_toList.mp hb)
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hent
    change i = a ∧ j = b at hread
    obtain ⟨rfl,rfl⟩ := hread
    exact he (mem_toList.mp hab)

def policy (d : I → ℝ) (T : Finset I) (k e : ℕ) : Controller (Option (Plan I k e)) I
  | none => fun _ => .stop none
  | some p => script d (keep d T) (schedule p)

omit [Fintype I] in
theorem policy_none (d : I → ℝ) (T : Finset I) (k e : ℕ) (A : I → I → ℂ) :
    Valid (policy d T k e none) (oracle A) [] [] none := rfl

omit [Fintype I] in
theorem policy_terminates (d : I → ℝ) (T : Finset I) (k e : ℕ) :
    Terminates (policy d T k e) := by
  rintro (_|p) A
  · exact ⟨_,_,policy_none d T k e A⟩
  · exact ⟨_,_,run d A (keep d T) (schedule p)⟩

theorem policy_sound (d : I → ℝ) (T : Finset I) (k e : ℕ) :
    Sound d (policy d T k e) k e T.card := by
  rintro (_|p) A _ ts o hv
  · obtain ⟨rfl,rfl⟩ := valid_unique _ _ hv (policy_none d T k e A)
    exact ⟨Nat.zero_le _,Nat.zero_le _,fun B h => by contradiction⟩
  · obtain ⟨rfl,rfl⟩ := valid_unique _ _ hv (run d A (keep d T) (schedule p))
    have hb := schedule_budget A p
    refine ⟨hb.1,hb.2,?_⟩
    intro B ho
    unfold result at ho
    split at ho
    · cases ho
      exact keep_rank _ _
    · contradiction

theorem contract_none (d : I → ℝ) (T : Finset I) (k e : ℕ) (correct : Prop) :
    ¬ Contract d (policy d T k e) T.card correct none := by
  rintro ⟨⟨ts,B,hv⟩,_⟩
  cases (valid_unique _ _ hv (policy_none d T k e (AdaptiveCapture.diag d))).2

theorem contract_some (h : Top d T c) (p : Plan I k e) (correct : Prop) :
    Contract d (policy d T k e) T.card correct (some p) := by
  have hv := run_ref d (keep d T) (schedule p)
  have hi : referenceIssue d (policy d T k e) (some p) := ⟨_,_,hv⟩
  refine ⟨hi,fun _ => ?_⟩
  have he := (valid_unique _ _ (reference_valid d _ _ hi) hv).2
  rw [Option.some.inj he]
  exact reference_success h

theorem failure_none (d : I → ℝ) (T : Finset I) (k e : ℕ) (A : Matrix I I ℂ) :
    ¬ Failure (policy d T k e) T.card A none := by
  rintro ⟨ts,B,hv,_⟩
  cases (valid_unique _ _ hv (policy_none d T k e A)).2

theorem failure_some (hA : Input d A) (T : Finset I) (p : Plan I k e) :
    Failure (policy d T k e) T.card A (some p) ↔
      Miss p (unorderedHits A) ∧ ¬Success T.card A (keep d T) := by
  have hv := run d A (keep d T) (schedule p)
  rw [←agrees_iff hA p]
  constructor
  · rintro ⟨ts,B,ht,hbad⟩
    have he := (valid_unique _ _ ht hv).2
    unfold result at he
    split at he
    · cases he
      exact ⟨‹_›,hbad⟩
    · contradiction
  · rintro ⟨hm,hbad⟩
    rw [result,ite_eq_left hm] at hv
    exact ⟨_,_,hv,hbad⟩

end P10.Global
#print axioms P10.Global.policy_sound
#print axioms P10.Global.policy_terminates
#print axioms P10.Global.contract_some
#print axioms P10.Global.failure_some
