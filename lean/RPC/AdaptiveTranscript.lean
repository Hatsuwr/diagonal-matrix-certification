module

public import Lean

@[expose] public section

namespace AdaptiveTranscript

universe u v w
variable {Q : Type u} {P : Type v} {O : Type w}

inductive Action (Q : Type u) (O : Type w) where
  | ask : Q → Action Q O
  | stop : O → Action Q O

abbrev History (Q : Type u) (P : Type v) := List (Q × P)

def Valid (step : History Q P → Action Q O) (answer : Q → P) :
    History Q P → History Q P → O → Prop
  | [], h, out => step h = .stop out
  | z :: ts, h, out =>
    step h = .ask z.1 ∧ answer z.1 = z.2 ∧
      Valid step answer ts (z :: h) out

/-- Agreement on the whole reference trace is necessary and sufficient for
    validity of EXACTLY that terminating trace on another oracle. -/
theorem replay_iff (step : History Q P → Action Q O) (ref alt : Q → P)
    {ts h : History Q P} {out : O} (hr : Valid step ref ts h out) :
    Valid step alt ts h out ↔ (∀ z ∈ ts, alt z.1 = ref z.1) := by
  induction ts generalizing h with
  | nil =>
    constructor
    · intro _ z hz
      simp at hz
    · intro _
      exact hr
  | cons z ts ih =>
    rcases z with ⟨q, p⟩
    change step h = .ask q ∧ ref q = p ∧
      Valid step ref ts ((q,p)::h) out at hr
    change (step h = .ask q ∧ alt q = p ∧
      Valid step alt ts ((q,p)::h) out) ↔ _
    have htail : Valid step alt ts ((q,p)::h) out ↔
        (∀ z ∈ ts, alt z.1 = ref z.1) := by
      apply ih
      exact hr.2.2
    constructor
    · intro ha z hz
      simp only [List.mem_cons] at hz
      rcases hz with hhead | hrest
      · subst z
        exact ha.2.1.trans hr.2.1.symm
      · exact htail.mp ha.2.2 z hrest
    · intro hm
      have hhead : alt q = ref q := hm (q,p) (by simp)
      refine ⟨hr.1, hhead.trans hr.2.1, htail.mpr ?_⟩
      intro z hz
      exact hm z (by simp [hz])

/-- Deterministic validity means there is at most one terminating trace/outcome
from a given history, even if a query appears several times. -/
theorem valid_unique (step : History Q P → Action Q O) (answer : Q → P)
    {xs ys h : History Q P} {a b : O}
    (ha : Valid step answer xs h a) (hb : Valid step answer ys h b) :
    xs = ys ∧ a = b := by
  induction xs generalizing ys h a b with
  | nil =>
    change step h = .stop a at ha
    cases ys with
    | nil =>
      change step h = .stop b at hb
      have he : Action.stop (Q := Q) a = Action.stop (Q := Q) b :=
        ha.symm.trans hb
      exact ⟨rfl, Action.stop.inj he⟩
    | cons y ys =>
      change step h = .ask y.1 ∧ answer y.1 = y.2 ∧
        Valid step answer ys (y::h) b at hb
      have he := ha.symm.trans hb.1
      cases he
  | cons x xs ih =>
    rcases x with ⟨q, p⟩
    change step h = .ask q ∧ answer q = p ∧
      Valid step answer xs ((q,p)::h) a at ha
    cases ys with
    | nil =>
      change step h = .stop b at hb
      have he := ha.1.symm.trans hb
      cases he
    | cons y ys =>
      rcases y with ⟨q', p'⟩
      change step h = .ask q' ∧ answer q' = p' ∧
        Valid step answer ys ((q',p')::h) b at hb
      have hq : q = q' := Action.ask.inj (ha.1.symm.trans hb.1)
      subst q'
      have hp : p = p' := ha.2.1.symm.trans hb.2.1
      subst p'
      have ht : xs = ys ∧ a = b := by
        exact ih ha.2.2 hb.2.2
      exact ⟨congrArg (List.cons (q,p)) ht.1, ht.2⟩

/-- Once the reference issues, replay does not merely preserve the output:
it witnesses termination on the identical full transcript. -/
theorem replay_issues {B : Type w}
    (step : History Q P → Action Q (Option B)) (ref alt : Q → P)
    {ts h : History Q P} {b : B} (hr : Valid step ref ts h (some b))
    (agree : ∀ z ∈ ts, alt z.1 = ref z.1) :
    Valid step alt ts h (some b) :=
  (replay_iff step ref alt hr).mpr agree

end AdaptiveTranscript
