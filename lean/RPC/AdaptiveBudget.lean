module

public import RPC.AdaptiveFinite

@[expose] public section

noncomputable section
open Finset
namespace AdaptiveBudget
open AdaptiveTranscript AdaptiveCapture AdaptiveFinite

variable {I : Type} [Fintype I] [DecidableEq I]

def columnCalls : Trace I → ℕ
  | [] => 0
  | (.column _, _) :: ts => columnCalls ts + 1
  | (.entry _ _, _) :: ts => columnCalls ts

def entryCalls : Trace I → ℕ
  | [] => 0
  | (.column _, _) :: ts => entryCalls ts
  | (.entry _ _, _) :: ts => entryCalls ts + 1

omit [Fintype I] [DecidableEq I] in
theorem queriedColumns_length (ts : Trace I) :
    (queriedColumns ts).length = columnCalls ts := by
  induction ts with
  | nil => rfl
  | cons z ts ih =>
    rcases z with ⟨q,p⟩
    cases q <;> simp [queriedColumns,columnCalls,ih]

omit [Fintype I] in
theorem setCard_le_length (xs : List I) : xs.toFinset.card ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.toFinset_cons,List.length_cons]
    by_cases ha : a ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      exact ih.trans (Nat.le_succ _)
    · rw [Finset.card_insert_of_notMem ha]
      exact Nat.succ_le_succ ih

omit [Fintype I] in
theorem columnSet_card_le_calls (ts : Trace I) :
    (columnSet ts).card ≤ columnCalls ts := by
  unfold columnSet
  rw [← queriedColumns_length ts]
  exact setCard_le_length (queriedColumns ts)

omit [Fintype I] in
theorem scalarEdges_length_le_calls (ts : Trace I) :
    (scalarEdges ts).length ≤ entryCalls ts := by
  induction ts with
  | nil => simp [scalarEdges,entryCalls]
  | cons z ts ih =>
    rcases z with ⟨q,p⟩
    cases q with
    | column j => simpa [scalarEdges,entryCalls] using ih
    | entry a b =>
      by_cases hab : a = b
      · simpa [scalarEdges,entryCalls,hab] using ih.trans (Nat.le_succ _)
      · simpa [scalarEdges,entryCalls,hab] using Nat.succ_le_succ ih

/-- Minimal symmetric neighbors, via raw oriented incidence lists.
Every edge occurrence contributes TWO incidences even if repeated or a loop. -/
def rawNeighbors (i : I) : List (I × I) → List I
  | [] => []
  | (a,b) :: G =>
    (if i = a then [b] else []) ++ (if i = b then [a] else []) ++ rawNeighbors i G

def neighbors (G : List (I × I)) (i : I) : Finset I :=
  (rawNeighbors i G).toFinset

omit [Fintype I] in
theorem mem_raw_neighbors (i j : I) (G : List (I × I)) :
    j ∈ rawNeighbors i G ↔ (i,j) ∈ G ∨ (j,i) ∈ G := by
  induction G with
  | nil => simp [rawNeighbors]
  | cons e G ih =>
    rcases e with ⟨a,b⟩
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [rawNeighbors,ha,hb,ih,List.mem_cons,Prod.mk.injEq] <;> aesop

omit [Fintype I] in
theorem mem_neighbors (i j : I) (G : List (I × I)) :
    j ∈ neighbors G i ↔ (i,j) ∈ G ∨ (j,i) ∈ G := by
  simp [neighbors,mem_raw_neighbors]

omit [Fintype I] in
theorem neighbors_noloop (ts : Trace I) :
    ∀ i, i ∉ neighbors (scalarEdges ts) i := by
  intro i hi
  rcases (mem_neighbors i i (scalarEdges ts)).mp hi with h | h
  · exact edges_noloop ts (i,i) h rfl
  · exact edges_noloop ts (i,i) h rfl

omit [Fintype I] in
theorem neighbors_cover (ts : Trace I) :
    ∀ i a b, (a,b) ∈ scalarEdges ts →
      (a=i → b ∈ neighbors (scalarEdges ts) i) ∧
      (b=i → a ∈ neighbors (scalarEdges ts) i) := by
  intro i a b he
  constructor
  · intro hi
    subst a
    exact (mem_neighbors i b (scalarEdges ts)).mpr (Or.inl he)
  · intro hi
    subst b
    exact (mem_neighbors i a (scalarEdges ts)).mpr (Or.inr he)

omit [Fintype I] in
theorem raw_length_cons (i a b : I) (G : List (I × I)) :
    (rawNeighbors i ((a,b)::G)).length =
      (if i=a then 1 else 0)+(if i=b then 1 else 0)+(rawNeighbors i G).length := by
  have ha : (if i=a then [b] else []).length = (if i=a then 1 else 0) := by
    by_cases h : i=a <;> simp [h]
  have hb : (if i=b then [a] else []).length = (if i=b then 1 else 0) := by
    by_cases h : i=b <;> simp [h]
  simp only [rawNeighbors,List.length_append,ha,hb,Nat.add_assoc]

/-- Exact incidence count before deduplication. -/
theorem raw_degree_sum (G : List (I × I)) :
    ∑ i : I, (rawNeighbors i G).length = 2*G.length := by
  induction G with
  | nil => simp [rawNeighbors]
  | cons e G ih =>
    rcases e with ⟨a,b⟩
    have ha : (∑ i : I, if i=a then (1:ℕ) else 0) = 1 := by simp
    have hb : (∑ i : I, if i=b then (1:ℕ) else 0) = 1 := by simp
    calc
      (∑ i : I,(rawNeighbors i ((a,b)::G)).length) =
          ∑ i : I, ((if i=a then 1 else 0)+(if i=b then 1 else 0)
            +(rawNeighbors i G).length) :=
        sum_congr rfl fun i _ => raw_length_cons i a b G
      _ = 2*((a,b)::G).length := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,ha,hb,ih,List.length_cons]
        omega

theorem degree_sum_le (G : List (I × I)) :
    ∑ i : I,(neighbors G i).card ≤ 2*G.length := by
  calc
    _ ≤ ∑ i : I,(rawNeighbors i G).length :=
      sum_le_sum fun i _ => setCard_le_length (rawNeighbors i G)
    _ = _ := raw_degree_sum G

theorem degree_sum_budget (ts : Trace I) {e : ℕ} (he : entryCalls ts ≤ e) :
    ∑ i : I,(neighbors (scalarEdges ts) i).card ≤ 2*e := by
  exact (degree_sum_le (scalarEdges ts)).trans
    (Nat.mul_le_mul_left 2 ((scalarEdges_length_le_calls ts).trans he))

private theorem pow_decreasing {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) : a^n ≤ a^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hk : ∀ k : ℕ,a^k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc
        _ ≤ a^k*1 := mul_le_mul_of_nonneg_left ha1 (pow_nonneg ha k)
        _ ≤ 1 := by simpa using ih
  rw [pow_add]
  simpa using mul_le_mul_of_nonneg_left (hk k) (pow_nonneg ha m)

private theorem rate_nonneg {p : ℝ} (hp : 0 < p) (hp' : p < 1) (r : ℕ) :
    0 ≤ Avoidance.rate p r := by
  have hs : 0 ≤ Avoidance.survive p := by
    unfold Avoidance.survive
    split
    · norm_num
    · exact mul_nonneg (mul_nonneg (by norm_num) hp.le) (sub_nonneg.mpr hp'.le)
  unfold Avoidance.rate
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hs)

omit [Fintype I] in
theorem graph_factor_budget (ts : Trace I) {k e r : ℕ} {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hk : columnCalls ts ≤ k) (he : entryCalls ts ≤ e) :
    (1-p)^k * (max 0 (1-Avoidance.rate p r))^e ≤
      (1-p)^(columnSet ts).card * (max 0 (1-Avoidance.rate p r))^(scalarEdges ts).length := by
  have hc := (columnSet_card_le_calls ts).trans hk
  have hs := (scalarEdges_length_le_calls ts).trans he
  have h0 : 0 ≤ 1-p := sub_nonneg.mpr hp'.le
  have h1 : 1-p ≤ 1 := by linarith
  have hm0 : 0 ≤ max 0 (1-Avoidance.rate p r) := le_max_left _ _
  have hm1 : max 0 (1-Avoidance.rate p r) ≤ 1 :=
    max_le (by norm_num) (by linarith [rate_nonneg hp hp' r])
  exact mul_le_mul (pow_decreasing h0 h1 hc) (pow_decreasing hm0 hm1 hs)
    (pow_nonneg hm0 e) (pow_nonneg h0 _)

/-- Uniform deficit bound from the actual mixed query counters.
No degree hypothesis remains to be supplied by the caller. -/
theorem deficit_budget (ts : Trace I) {k e r : ℕ} {p η σ : ℝ}
    (hp : 0 ≤ p) (hη : 0 ≤ η) (hk : columnCalls ts ≤ k) (he : entryCalls ts ≤ e) :
    Paper10SingleTape.deficit (columnSet ts) (neighbors (scalarEdges ts)) p η σ r ≤
      σ+η*((k:ℝ)*p+2*(e:ℝ)*(p^2/r)) := by
  have hcol : ((columnSet ts).card : ℝ) ≤ (k:ℝ) := by
    exact_mod_cast (columnSet_card_le_calls ts).trans hk
  have hdeg_nat := degree_sum_budget ts he
  have hdeg : (∑ i : I, ((neighbors (scalarEdges ts) i).card : ℝ)) ≤ 2*(e:ℝ) := by
    exact_mod_cast hdeg_nat
  have hdiv : 0 ≤ p^2/(r:ℝ) := by positivity
  unfold Paper10SingleTape.deficit
  exact add_le_add (le_rfl : σ ≤ σ) (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hcol hp)
      (mul_le_mul_of_nonneg_right hdeg hdiv)) hη)

/-- Budget-parameterized relative one-tape bound: explicit column/entry
action counts replace graph-cardinality, degree and neighbor hypotheses.
The controller itself must still supply its stated actual query budgets. -/
theorem relative_tape_budget (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) (h1 : ∑ i,d i = 1)
    (ts : Trace I) (B : Matrix I I ℂ)
    {r k e : ℕ} (hcolumns : columnCalls ts ≤ k) (hentries : entryCalls ts ≤ e)
    (tau : ℕ → Matrix I I ℂ → ℝ)
    (htail : ∀ (x : I → Avoidance.Label r) (s : I → Bool),
      tau r (altMatrix d x s) ≤ 1-Avoidance.msum d x)
    (U : Finset I) (hrank : B.rank ≤ U.card)
    (q : ℝ) (hq : 0 ≤ q) (hi : ∀ i ∈ U,q ≤ d i) (ho : ∀ i ∉ U,d i ≤ q)
    {p η σ v t eps b c : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (hη : 0 ≤ η) (he : ∀ i,d i ≤ η)
    (hs : 0 < σ) (hs' : σ^2 = p*(1-p)*η) (hv : 0 < v) (ht : 0 < t)
    (heps : 0 ≤ eps)
    (hgap : (1+eps)*(1-p+v) ≤ 1-(∑ i ∈ U,d i)-t)
    (hb : (σ+η*((k:ℝ)*p+2*(e:ℝ)*(p^2/r)))/v ≤ b) (hb1 : b ≤ 1)
    (hc : (2*(η*(∑ i ∈ U,d i)))/(2*(η*(∑ i ∈ U,d i))+t^2) ≤ c)
    (hc1 : c ≤ 1) :
    (1-b)*(1-c)*((1-p)^k*(max 0 (1-Avoidance.rate p r))^e) ≤
      Avoidance.avg p (fun x : I → Avoidance.Label r =>
        ∑ s : I → Bool, (Fintype.card (I → Bool) : ℝ)⁻¹ *
          Avoidance.bit (proxyFailure d x s ts B (badRelative tau r eps))) := by
  have hb' : Paper10SingleTape.deficit (columnSet ts)
      (neighbors (scalarEdges ts)) p η σ r / v ≤ b :=
    (div_le_div_of_nonneg_right
      (deficit_budget (r := r) ts hp.le hη hcolumns hentries) hv.le).trans hb
  exact relative_tape d hd h1 ts B tau htail U hrank q hq hi ho
    (neighbors (scalarEdges ts)) (neighbors_noloop ts) (neighbors_cover ts)
    hp hp' hr hη he hs hs' hv ht heps hgap hb' hb1 hc hc1
    (graph_factor_budget (r := r) ts hp hp' hcolumns hentries)

end AdaptiveBudget
