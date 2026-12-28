module

public import P10.GlobalControl

@[expose] public section

/-! A controller that asks one predetermined list of queries, issuing
its fixed answer exactly when every answer matches the diagonal oracle.
The actual history contains replies in reverse chronological order. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open AdaptiveTranscript AdaptiveCapture AdaptiveBudget AdaptiveController
open scoped Classical
namespace P10.Global

variable {I : Type}

def record (A : Matrix I I ℂ) (qs : List (Query I)) : Trace I :=
  qs.map fun q => (q,oracle A q)

variable [DecidableEq I]

def agrees (d : I → ℝ) (A : Matrix I I ℂ) (qs : List (Query I)) : Prop :=
  ∀ q ∈ qs, oracle A q = oracle (AdaptiveCapture.diag d) q

def result (d : I → ℝ) (A B : Matrix I I ℂ) (qs : List (Query I)) :=
  if agrees d A qs then some B else none

def script (d : I → ℝ) (B : Matrix I I ℂ) (qs : List (Query I)) (hist : Trace I) :
    Action (Query I) (Option (Matrix I I ℂ)) :=
  match qs.drop hist.length with
  | q::_ => .ask q
  | [] => .stop (if ∀ z ∈ hist, z.2 = oracle (AdaptiveCapture.diag d) z.1 then some B else none)

theorem run_aux (d : I → ℝ) (A B : Matrix I I ℂ) (a b : List (Query I)) :
    Valid (script d B (a ++ b)) (oracle A) (record A b) (record A a).reverse
      (result d A B (a ++ b)) := by
  induction b generalizing a with
  | nil => simp [Valid,script,record,result,agrees]
  | cons q b ih =>
    change script d B (a ++ q::b) (record A a).reverse = .ask q ∧
      oracle A q = oracle A q ∧
      Valid (script d B (a ++ q::b)) (oracle A) (record A b)
        ((q,oracle A q)::(record A a).reverse) (result d A B (a ++ q::b))
    refine ⟨by simp [script,record],rfl,?_⟩
    simpa [record] using ih (a ++ [q])

theorem run (d : I → ℝ) (A B : Matrix I I ℂ) (qs : List (Query I)) :
    Valid (script d B qs) (oracle A) (record A qs) [] (result d A B qs) := by
  simpa [record] using run_aux d A B [] qs

theorem run_ref (d : I → ℝ) (B : Matrix I I ℂ) (qs : List (Query I)) :
    Valid (script d B qs) (oracle (AdaptiveCapture.diag d)) (record (diagR d) qs) [] (some B) := by
  have h := run d (diagR d) B qs
  have ha : agrees d (diagR d) qs := by
    intro q _
    rw [ref_eq]
  rwa [result,ite_eq_left ha,ref_eq] at h

omit [DecidableEq I] in
theorem record_calls (A : Matrix I I ℂ) (cs : List I) (es : List (I × I)) :
    let qs := cs.map Query.column ++ es.map (fun z => Query.entry z.1 z.2)
    columnCalls (record A qs) = cs.length ∧ entryCalls (record A qs) = es.length := by
  induction cs with
  | nil =>
    induction es with
    | nil => exact ⟨rfl,rfl⟩
    | cons p ps ih =>
      simpa [record,entryCalls,columnCalls] using ih
  | cons i cs ih => simpa [record,entryCalls,columnCalls] using ih

variable {k e : ℕ}

omit [DecidableEq I] in
theorem schedule_budget (A : Matrix I I ℂ) (p : Plan I k e) :
    columnCalls (record A (schedule p)) ≤ k ∧ entryCalls (record A (schedule p)) ≤ e := by
  obtain ⟨h₁,h₂⟩ := record_calls A p.val.1.toList p.val.2.toList
  unfold schedule
  rw [h₁,h₂,length_toList,length_toList]
  exact p.property

end P10.Global
#print axioms P10.Global.run
#print axioms P10.Global.run_ref
#print axioms P10.Global.schedule_budget
