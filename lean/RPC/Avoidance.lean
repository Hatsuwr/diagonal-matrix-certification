module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section
namespace Avoidance
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
abbrev Label (r : ℕ) := Option (Fin r)

def law (p : ℝ) : Label r → ℝ
  | none => 1-p
  | some _ => p/r

def bit (P : Prop) : ℝ := if P then 1 else 0
theorem bit_yes {P : Prop} (h : P) : bit P = 1 := by simp [bit,h]
theorem bit_no {P : Prop} (h : ¬ P) : bit P = 0 := by simp [bit,h]
theorem bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num
theorem bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [bit,h]
theorem bit_not (P : Prop) : bit (¬P) = 1 - bit P := by
  by_cases h : P <;> simp [bit,h]

theorem law_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Label r) : 0 ≤ law p x := by
  cases x with
  | none => exact sub_nonneg.mpr hp'
  | some i => exact div_nonneg hp (Nat.cast_nonneg r)

theorem law_sum (hr : 0 < r) (p : ℝ) : ∑ a : Label r, law p a = 1 := by
  rw [Fintype.sum_option]
  simp only [law, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (r : ℝ) ≠ 0 := by positivity
  field_simp
  ring

def mass (p : ℝ) (x : V → Label r) := ∏ i, law p (x i)
def avg (p : ℝ) (f : (V → Label r) → ℝ) := ∑ x, mass p x * f x

theorem total (hr : 0 < r) (p : ℝ) :
    avg p (fun _ : V → Label r => 1) = 1 := by
  unfold avg mass
  simp only [mul_one]
  rw [← Fintype.prod_sum (fun (_ : V) (a : Label r) => law p a)]
  simp [law_sum hr]

def swapAt (i : V) (u : (V → Label r) × Label r) :=
  (update u.1 i u.2, u.1 i)

theorem resample (hr : 0 < r) (p : ℝ) (i : V) (f : (V → Label r) → ℝ) :
    avg p f = avg p (fun x => ∑ a, law p a * f (update x i a)) := by
  have inv : Involutive (swapAt (r := r) i) := by
    intro u
    simp [swapAt,Function.update_idem]
  let e : ((V → Label r) × Label r) ≃ ((V → Label r) × Label r) :=
    ⟨swapAt i,swapAt i,inv,inv⟩
  have conserve (x : V → Label r) (a : Label r) :
      mass p x * law p a = mass p (update x i a) * law p (x i) := by
    unfold mass
    rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ (fun j => law p (update x i a j)) (mem_univ i)]
    have he : (∏ j ∈ univ.erase i,law p (update x i a j)) =
        ∏ j ∈ univ.erase i,law p (x j) := by
      refine prod_congr rfl fun j hj => ?_
      rw [update_of_ne (mem_erase.mp hj).1]
    rw [he,update_self]
    ring
  let F := fun u : (V → Label r) × Label r => mass p u.1 * law p u.2 * f u.1
  have hh := e.sum_comp F
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  change (∑ x : V → Label r,∑ a : Label r,mass p (update x i a)*law p (x i)*f (update x i a)) =
      ∑ x : V → Label r,∑ a : Label r,mass p x * law p a * f x at hh
  simp only [← conserve, ← Finset.sum_mul, ← Finset.mul_sum, law_sum hr, mul_one] at hh
  unfold avg
  simp only [Finset.mul_sum,← mul_assoc]
  exact hh.symm

theorem two (hr : 0 < r) (p : ℝ) (i j : V) (f : (V → Label r) → ℝ) :
    avg p f = avg p (fun x => ∑ a, law p a * ∑ b, law p b *
          f (update (update x i a) j b)) := by
  rw [resample hr p j f]
  exact resample hr p i _

def survive (p : ℝ) : ℝ := if p ≤ 1/2 then 1 else 4*p*(1-p)
def rate (p : ℝ) (r : ℕ) : ℝ := p^2/(r*survive p)
def bad (a b : Label r) := a ≠ none ∧ a = b

/-- Conditional conflict after previously exposed constraints have reduced
    both palettes to sets with common *probability mass* z. -/
theorem scalar {p z x y : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (hz : 0 ≤ z) (hzp : z ≤ p) (hx : z ≤ x) (hy : z ≤ y) :
    (p/r)*z ≤ rate p r * ((1-p+x)*(1-p+y)) := by
  have hmin : 0 ≤ 1-p+z := by linarith
  have hm : (1-p+z)^2 ≤ (1-p+x)*(1-p+y) := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith) hmin (by linarith)
  have h1 : 0 < survive p := by
    unfold survive
    split
    · norm_num
    · have : 0 < 1-p := by linarith
      positivity
  have hb : z * survive p ≤ p*(1-p+z)^2 := by
    unfold survive
    split
    next h =>
      have hd : 0 ≤ (p-z)*(1-2*p) := mul_nonneg (by linarith) (by linarith)
      nlinarith [hd,
        mul_nonneg hp.le (sq_nonneg (p-z))]
    next => nlinarith [mul_nonneg hp.le (sq_nonneg (1-p-z))]
  have h := hb.trans (mul_le_mul_of_nonneg_left hm hp.le)
  unfold rate
  have hr' : 0 < (r:ℝ) := by positivity
  field_simp
  nlinarith

def palette (p : ℝ) (A : Label r → Prop) :=
  ∑ c : Fin r, p/r * bit (A (some c))

theorem box (A B : Label r → Prop) (ha : A none) (hb : B none)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) :
    (∑ a,law p a*∑ b, law p b*bit (A a ∧ B b ∧ bad a b)) ≤
    rate p r * (∑ a,law p a*∑ b,law p b*bit (A a ∧ B b)) := by
  let C : Label r → Prop := fun a => A a ∧ B a
  have hz : 0 ≤ palette p C :=
    sum_nonneg fun _ _ => mul_nonneg (by positivity) (bit_nn _)
  have hz' : palette p C ≤ p := by
    calc
      _ ≤ ∑ _c : Fin r, p/r := by
        apply sum_le_sum
        intro c _
        unfold bit
        split
        · simp
        · simp only [mul_zero]; positivity
      _ = p := by
        rw [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀]
        positivity
  have hx : palette p C ≤ palette p A := by
    apply sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : C (some c)
    · rw [bit_yes h, bit_yes h.1]
    · rw [bit_no h]; exact bit_nn _
  have hy : palette p C ≤ palette p B := by
    apply sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : C (some c)
    · rw [bit_yes h, bit_yes h.2]
    · rw [bit_no h]; exact bit_nn _
  have splitSum (F : Label r → Prop) (h : F none) :
      (∑ a, law p a * bit (F a)) = 1-p+palette p F := by
    rw [Fintype.sum_option,bit_yes h,mul_one]
    rfl
  have hit (a : Fin r) :
      (∑ b, law p b * bit (A (some a) ∧ B b ∧ bad (some a) b)) =
        p/r * bit (C (some a)) := by
    rw [sum_eq_single (some a)]
    · simp [bad,law,C]
    · intro b _ h
      rw [bit_no (fun ht => h ht.2.2.2.symm),mul_zero]
    · simp
  have he : (∑ a, law p a * ∑ b, law p b * bit (A a ∧ B b ∧ bad a b)) =
          (p/r) * palette p C := by
    rw [Fintype.sum_option]
    have he' (b : Label r) : bit (A none ∧ B b ∧ bad none b) = 0 :=
      bit_no fun h => h.2.2.1 rfl
    simp only [he',mul_zero,sum_const_zero,zero_add,hit]
    simp only [law,palette,Finset.mul_sum]
  have hd : (∑ a, law p a * ∑ b, law p b * bit (A a ∧ B b)) =
      (1-p+palette p A)*(1-p+palette p B) := by
    rw [← splitSum A ha,← splitSum B hb]
    rw [Finset.sum_mul]
    simp only [bit_and,Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  rw [he,hd]
  exact scalar hp hp' hr hz hz' hx hy

def clear (S : Finset V) (G : List (V × V)) (x : V → Label r) :=
  (∀ i ∈ S, x i = none) ∧ (∀ i j, (i,j) ∈ G → ¬ bad (x i) (x j))

omit [Fintype V] in
theorem clear_cut {S : Finset V} {G : List (V × V)} {x : V → Label r}
    (h : clear S G x) (i : V) : clear S G (update x i none) := by
  constructor
  · intro v hv
    by_cases hi : v = i
    · simp [hi]
    · simpa [hi] using h.1 v hv
  · intro u v he
    by_cases hu : u = i
    · simp [hu,bad]
    by_cases hv : v = i
    · simp [hv,bad]
    simpa [hu,hv] using h.2 u v he

def set2 (x : V → Label r) (i j : V) (a b : Label r) :=
  update (update x i a) j b

omit [Fintype V] in
theorem rectangle (S : Finset V) (G : List (V × V)) (x : V → Label r)
    (i j : V) (hne : i ≠ j) (hf : (i,j) ∉ G) (hg : (j,i) ∉ G) (a b : Label r) :
    clear S G (set2 x i j a b) ↔
      clear S G (set2 x i j a none) ∧ clear S G (set2 x i j none b) := by
  constructor
  · intro h
    constructor
    · simpa [set2,update_idem] using clear_cut h j
    · have e : update (set2 x i j a b) i none = set2 x i j none b := by
        funext k
        by_cases hi : k = i
        · simp [set2,hi,hne]
        simp [set2,update_apply,hi]
      rw [← e]
      exact clear_cut h i
  · rintro ⟨h1,h2⟩
    constructor
    · intro k hk
      by_cases hj : k = j
      · simpa [set2,hj] using h2.1 k hk
      simpa [set2,hj] using h1.1 k hk
    · intro u v huv
      by_cases hu : u = j
      · have hv : v ≠ i := fun h => hg (by simpa [hu,h] using huv)
        simpa [set2,hu,hv,update_apply,hne.symm] using h2.2 u v huv
      by_cases hv : v = j
      · have hw : u ≠ i := fun h => hf (by simpa [hv,h] using huv)
        simpa [set2,hv,hw,update_apply,hne.symm] using h2.2 u v huv
      simpa [set2,hu,hv] using h1.2 u v huv

omit [Fintype V] in
theorem collision (S : Finset V) (G : List (V × V)) (x : V → Label r)
    (i j : V) (hne : i ≠ j) {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) :
    (∑ a,law p a*∑ b, law p b*bit (clear S G (set2 x i j a b) ∧ bad a b)) ≤
    rate p r * (∑ a,law p a*∑ b,law p b*bit (clear S G (set2 x i j a b))) := by
  have hr0 : 0 ≤ rate p r := by
    have h : 0 < 1-p := by linarith
    unfold rate survive
    split <;> positivity
  by_cases ok : clear S G (set2 x i j none none) ∧ (i,j) ∉ G ∧ (j,i) ∉ G
  · let A := fun a => clear S G (set2 x i j a none)
    let B := fun b => clear S G (set2 x i j none b)
    have aux (a b : Label r) : clear S G (set2 x i j a b) ↔ A a ∧ B b :=
      rectangle S G x i j hne ok.2.1 ok.2.2 a b
    simp only [aux, and_assoc]
    exact box A B ok.1 ok.1 hp hp' hr
  · have no (a b : Label r) : ¬(clear S G (set2 x i j a b) ∧ bad a b) := by
      rintro ⟨h,hb⟩
      apply ok
      refine ⟨?_,fun he => h.2 i j he ?_,fun he => h.2 j i he ?_⟩
      · have e : update (update (set2 x i j a b) i none) j none = set2 x i j none none := by
          funext k
          by_cases hv : k = j
          · simp [set2,hv]
          by_cases hu : k = i
          · simp [set2,hu,hne]
          simp [set2,hv,hu]
        rw [← e]
        exact clear_cut (clear_cut h i) j
      · simpa [set2,hne] using hb
      · have hb' : bad b a := ⟨fun hz => hb.1 (hb.2.trans hz),hb.2.symm⟩
        simpa [set2,hne] using hb'
    simp only [fun a b => bit_no (no a b),mul_zero,sum_const_zero]
    have hh := law_nn (r:=r) hp.le hp'.le
    exact mul_nonneg hr0 (sum_nonneg fun _ _ => mul_nonneg (hh _) (sum_nonneg fun _ _ =>
      mul_nonneg (hh _) (bit_nn _)))

def prob (p : ℝ) (S : Finset V) (G : List (V × V)) (r : ℕ) :=
    avg p (fun x : V → Label r => bit (clear S G x))

theorem avg_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (f : (V → Label r) → ℝ)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ avg p f :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => law_nn hp hp' _) (hf x)

theorem insert_edge {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (i j : V) (hne : i ≠ j) :
    max 0 (1-rate p r) * prob p S G r ≤ prob p S ((i,j)::G) r := by
  have hm : 0 ≤ prob p S G r := avg_nn hp.le hp'.le _ fun _ => bit_nn _
  rw [max_mul_of_nonneg _ _ hm,zero_mul]
  apply max_le (avg_nn hp.le hp'.le _ fun _ => bit_nn _)
  let hit := fun x : V → Label r => bit (clear S G x ∧ bad (x i) (x j))
  have hc : avg p hit ≤ rate p r * prob p S G r := by
    unfold prob
    rw [two hr p i j hit,two hr p i j (fun x : V → Label r => bit (clear S G x))]
    unfold avg
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => law_nn hp.le hp'.le _)
    have eq (a b : Label r) : hit (update (update x i a) j b) =
        bit (clear S G (set2 x i j a b) ∧ bad a b) := by simp [hit,set2,hne]
    simp only [eq]
    exact collision S G x i j hne hp hp' hr
  have hd : prob p S ((i,j)::G) r = prob p S G r - avg p hit := by
    unfold prob avg
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    have eq : clear S ((i,j)::G) x ↔ clear S G x ∧ ¬bad (x i) (x j) := by
      constructor
      · intro hx
        exact ⟨⟨hx.1,fun u v h => hx.2 u v (List.mem_cons_of_mem _ h)⟩,hx.2 i j (by simp)⟩
      · rintro ⟨hx,hb⟩
        refine ⟨hx.1,fun u v he => ?_⟩
        rcases List.mem_cons.mp he with he|he
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          exact hb
        exact hx.2 u v he
    unfold hit
    dsimp only
    rw [eq,bit_and,bit_not,bit_and]
    ring
  change (1-rate p r) * prob p S G r ≤ prob p S ((i,j)::G) r
  linarith

theorem force {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (i : V) :
    (1-p)*prob p S G r ≤ prob p (insert i S) G r := by
  unfold prob
  rw [resample hr p i (fun x : V → Label r => bit (clear (insert i S) G x))]
  unfold avg
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => law_nn hp.le hp'.le _)
  dsimp only
  rw [Fintype.sum_option]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ =>
    mul_nonneg (law_nn hp.le hp'.le _) (bit_nn _))
  change (1-p) * _ ≤ (1-p) * _
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  by_cases hh : clear S G x
  · have hd := clear_cut hh i
    have hk : clear (insert i S) G (update x i none) := by
      refine ⟨?_,hd.2⟩
      intro j hj
      rcases mem_insert.mp hj with h|h
      · simp [h]
      exact hd.1 j h
    rw [bit_yes hh,bit_yes hk]
  rw [bit_no hh]
  exact bit_nn _

/-- Every fixed transcript, with repeats and edges touching a forced vertex.
    Loops describe known diagonal requests and are omitted from the list. -/
theorem graph {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (hG : ∀ e ∈ G, e.1 ≠ e.2) :
    (1-p)^S.card * (max 0 (1-rate p r))^G.length ≤ prob p S G r := by
  induction G with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one]
    induction S using Finset.induction_on with
    | empty =>
      have h : (fun x : V → Label r => bit (clear ∅ [] x)) = fun _ => 1 := by
        funext x
        exact bit_yes (by simp [clear])
      rw [prob,h,total hr,card_empty,pow_zero]
    | @insert i S hi ih =>
      rw [card_insert_of_notMem hi,pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1-p)).trans (force hp hp' hr S [] i)
  | cons e G ih =>
    rcases e with ⟨i,j⟩
    have hh := ih (fun e he => hG e (List.mem_cons_of_mem _ he))
    rw [List.length_cons,pow_succ',mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hh (le_max_left _ _)).trans
      (insert_edge hp hp' hr S G i j (hG (i,j) (by simp)))

/-- Average a lower bound over issuing tapes. We allow an arbitrary set of tapes
    and support weight zero for all abstentions. The exception is measured in
    the original label law. 'loss' may already average over signs. -/
theorem fixed_input {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    {T : Type} [Fintype T] (w : T → ℝ) (S : T → Finset V) (G : T → List (V × V))
    (loss exception : T → (V → Label r) → ℝ)
    {ρ L b : ℝ} (hw : ∀ t,0 ≤ w t) (hρ : ρ ≤ ∑ t,w t) (hb : b ≤ L)
    (hG : ∀ t e,e ∈ G t → e.1 ≠ e.2)
    (hl : ∀ t,L ≤ (1-p)^(S t).card * (max 0 (1-rate p r))^(G t).length)
    (ht : ∀ t, avg p (exception t) ≤ b)
    (hm : ∀ t x,bit (clear (S t) (G t) x) - exception t x ≤ loss t x) :
    ∃ x : V → Label r, ρ*(L-b) ≤ ∑ t,w t * loss t x := by
  let F : (V → Label r) → ℝ := fun x => ∑ t,w t * loss t x
  have hmass (x : V → Label r) : 0 < mass p x := by
    apply prod_pos
    intro i _
    cases x i with
    | none => exact sub_pos.mpr hp'
    | some j => exact div_pos hp (by positivity)
  have tape (t : T) : L-b ≤ avg p (loss t) := by
    have h1 := (hl t).trans (graph hp hp' hr (S t) (G t) (hG t))
    apply le_trans (sub_le_sub h1 (ht t))
    unfold prob avg
    rw [← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hm t x) (hmass x).le
  have hswap : avg p F = ∑ t,w t * avg p (loss t) := by
    unfold avg F
    simp only [Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun x _ => by ring
  have he : ρ*(L-b) ≤ avg p F := by
    rw [hswap]
    apply le_trans (mul_le_mul_of_nonneg_right hρ (sub_nonneg.mpr hb))
    rw [Finset.sum_mul]
    exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (tape t) (hw t)
  have hz : (∑ x : V → Label r, mass p x) = 1 := by
    simpa [avg] using total (V:=V) hr p
  by_contra hn
  apply he.not_gt
  calc
    avg p F < ∑ x : V → Label r, mass p x * (ρ*(L-b)) := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro x _
      exact mul_lt_mul_of_pos_left (lt_of_not_ge (fun h => hn ⟨x,h⟩)) (hmass x)
    _ = ρ*(L-b) := by rw [← Finset.sum_mul,hz,one_mul]

/-- Conditioning only on avoidance cannot improve a nonnegative payoff which
    observes the other coordinates and bets on the site being marked. -/
def marked (a : Label r) : ℝ := bit (a ≠ none)

theorem site_payoff {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (i : V) (f : (V → Label r) → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    avg p (fun x => bit (clear S G x)*(marked (x i)-p)*f (update x i none)) ≤ 0 := by
  rw [resample hr p i]
  unfold avg
  apply sum_nonpos
  intro x _
  apply mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun _ _ => law_nn hp.le hp'.le _)
  dsimp only
  rw [Fintype.sum_option]
  simp only [update_self,update_idem,marked,bit,ne_eq,not_true_eq_false,Option.some_ne_none,
    not_false_eq_true,ite_true,ite_false,law]
  by_cases h : clear S G (update x i none)
  · rw [ite_eq_left h]
    have hpos : 0 ≤ p/r * (1 * (1-p) * f (update x i none)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (hf _))
    have hle : (∑ a : Fin r, p/r * ((if clear S G (update x i (some a)) then 1 else 0) *
        (1-p) * f (update x i none))) ≤
        ∑ _ : Fin r, p/r * (1 * (1-p) * f (update x i none)) := by
      apply sum_le_sum
      intro a _
      split
      · exact le_rfl
      · simpa using hpos
    apply le_trans (add_le_add le_rfl hle)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h0 : (r:ℝ) ≠ 0 := by positivity
    field_simp
    exact le_of_eq (by ring)
  · have hn (a : Fin r) : ¬clear S G (update x i (some a)) := by
      intro h'
      apply h
      simpa using clear_cut h' i
    simp [h,hn]

def msum (d : V → ℝ) (x : V → Label r) := ∑ i, d i * marked (x i)

theorem msum_remove (d : V → ℝ) (x : V → Label r) (i : V) :
    msum d (update x i none) = msum d x - d i * marked (x i) := by
  unfold msum
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => d j * marked (x j)) (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, d j * marked (update x i none j)) =
        ∑ j ∈ univ.erase i,d j * marked (x j) := by
    apply sum_congr rfl
    intro j hj
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [e,update_self]
  simp [marked,bit]

theorem gain {p d x : ℝ} (_hp : 0 < p) (hp' : p < 1) (hd : 0 ≤ d) (a : Label r) :
    (marked a-p)*max (x-p) 0 ≤
      (marked a-p)*max (x-d*marked a-p) 0 + (1-p)*d*marked a := by
  cases a with
  | none => simp [marked,bit]
  | some _ =>
    have hh : max (x-p) 0 ≤ max (x-d-p) 0 + d := by
      apply max_le <;> linarith [le_max_left (x-d-p) 0,le_max_right (x-d-p) 0]
    simp only [marked,bit,ne_eq,Option.some_ne_none,not_false_eq_true,ite_true,mul_one]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hh (by linarith)

theorem site_moment {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) (i : V) :
    avg p (fun x : V → Label r => bit (clear S G x)*(marked (x i)-p)*max (msum d x-p) 0)
      ≤ p*(1-p)*d i * prob p S G r := by
  let f := fun x : V → Label r => max (msum d x-p) 0
  have h1 := site_payoff hp hp' hr S G i f (fun _ => le_max_right _ _)
  have h2 := site_payoff hp hp' hr S G i (fun _ => 1) (fun _ => zero_le_one)
  have h3 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr hp'.le) (hd i)) h2
  unfold prob avg at *
  rw [Finset.mul_sum] at h3 ⊢
  have hb := add_nonpos h1 h3
  rw [← sum_add_distrib] at hb
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) hb
  intro x _
  have hh := gain (x:=msum d x) hp hp' (hd i) (x i)
  have hh' := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (show 0 ≤ mass p x from prod_nonneg fun _ _ => law_nn hp.le hp'.le _)
      (bit_nn (clear S G x)))
  dsimp only [f]
  rw [msum_remove]
  linarith only [hh']

/-- The weighted positive second moment on an arbitrary avoidance graph.
    This is unnormalized, hence valid even for very rare matching events. -/
theorem positive_moment {p η : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (d : V → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ht : ∑ i,d i = 1) (he : ∀ i, d i ≤ η) :
    avg p (fun x : V → Label r => bit (clear S G x)*(max (msum d x-p) 0)^2)
      ≤ p*(1-p)*η * prob p S G r := by
  let W := fun x : V → Label r => max (msum d x-p) 0
  have eq (x : V → Label r) : W x ^ 2 = (msum d x-p)*W x := by
    unfold W
    rcases le_total (msum d x-p) 0 with h|h
    · rw [max_eq_right h];ring
    · rw [max_eq_left h];ring
  have hm (x : V → Label r) : (∑ i,d i*(marked (x i)-p)) = msum d x-p := by
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,ht,one_mul,msum]
  have hprob : 0 ≤ prob p S G r := sum_nonneg fun x _ => mul_nonneg
    (prod_nonneg fun _ _ => law_nn hp.le hp'.le _) (bit_nn _)
  calc
    _ = ∑ i,d i * avg p (fun x : V → Label r =>
        bit (clear S G x)*(marked (x i)-p)*W x) := by
      unfold avg
      simp only [Finset.mul_sum]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun i (x : V → Label r) =>
        d i*(mass p x*(bit (clear S G x)*(marked (x i)-p)*W x)))]
      apply sum_congr rfl
      intro x _
      change mass p x * (bit (clear S G x)*W x^2) = _
      rw [eq,← hm, Finset.sum_mul, Finset.mul_sum,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i,d i*(p*(1-p)*η*prob p S G r) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hd i)
      apply (site_moment hp hp' hr S G d hd i).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (he i) (mul_nonneg hp.le (sub_nonneg.mpr hp'.le))) hprob
    _ = _ := by rw [← Finset.sum_mul,ht,one_mul]

omit [Fintype V] in
/-- Count blocked colors with multiplicity at their marked neighbors. -/
theorem blocked (S : Finset V) (G : List (V × V)) (i : V) (N : Finset V)
    (hi : i ∉ S) (hn : i ∉ N)
    (he : ∀ a b, (a,b) ∈ G → (a=i → b ∈ N) ∧ (b=i → a ∈ N))
    (x : V → Label r) (hc : clear S G (update x i none)) :
    (r:ℝ) - ∑ a : Fin r,bit (clear S G (update x i (some a))) ≤
        ∑ j ∈ N, marked (x j) := by
  have h (a : Fin r) : 1-bit (clear S G (update x i (some a))) ≤
      ∑ j ∈ N,bit (x j = some a) := by
    by_cases hz : ∃ j ∈ N, x j = some a
    · obtain ⟨j,hj,hx⟩ := hz
      have hh := single_le_sum (f:=fun j => bit (x j = some a)) (s:=N)
        (fun j _ => bit_nn _) hj
      rw [bit_yes hx] at hh
      exact le_trans (sub_le_self _ (bit_nn _)) hh
    have hh (j : V) (hj : j ∈ N) : x j ≠ some a := fun eq => hz ⟨j,hj,eq⟩
    have ok : clear S G (update x i (some a)) := by
      constructor
      · intro j hj
        have hji : j ≠ i := fun eq => hi (eq ▸ hj)
        simpa [hji] using hc.1 j hj
      · intro j k hjk
        by_cases hj : j = i
        · have hk := (he j k hjk).1 hj
          have hki : k ≠ i := fun eq => hn (eq ▸ hk)
          simp [hj,hki,bad,Ne.symm (hh k hk)]
        by_cases hk : k = i
        · have hji := (he j k hjk).2 hk
          simp [hj,hk,bad,hh j hji]
        simpa [hj,hk] using hc.2 j k hjk
    rw [bit_yes ok,sub_self]
    exact sum_nonneg fun _ _ => bit_nn _
  have hsum := sum_le_sum (s:=univ) fun a _ => h a
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    sum_comm (s:=univ) (t:=N)] at hsum
  refine hsum.trans (sum_le_sum fun j _ => ?_)
  cases x j with
  | none => simp [bit,marked]
  | some c => simp [marked,bit]

/-- Deficit charged to neighboring marks under the same avoidance event. -/
theorem charge {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (i : V) (N : Finset V)
    (hi : i ∉ S) (hn : i ∉ N)
    (he : ∀ a b, (a,b) ∈ G → (a=i → b ∈ N) ∧ (b=i → a ∈ N)) :
    avg p (fun x : V → Label r =>
      bit (clear S G x) * (p-marked (x i)-p/r*(∑ j ∈ N, marked (x j)))) ≤ 0 := by
  rw [resample hr p i]
  unfold avg
  apply sum_nonpos
  intro x _
  apply mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun _ _ => law_nn hp.le hp'.le _)
  dsimp only
  have hs (a : Label r) : (∑ j ∈ N, marked (update x i a j)) = ∑ j ∈ N, marked (x j) := by
    apply sum_congr rfl
    intro j hj
    rw [update_of_ne (show j ≠ i from fun eq => hn (eq ▸ hj))]
  by_cases hc : clear S G (update x i none)
  · rw [Fintype.sum_option]
    simp only [hs,bit_yes hc,update_self,law]
    let Z := ∑ j ∈ N, marked (x j)
    have zn : 0 ≤ Z := sum_nonneg fun _ _ => bit_nn _
    let B := fun a : Fin r => bit (clear S G (update x i (some a)))
    have hb : (r:ℝ) - (∑ a,B a) ≤ Z := blocked S G i N hi hn he x hc
    have h0 : marked (none : Label r) = 0 := by simp [marked,bit]
    have h1 (a : Fin r) : marked (some a) = 1 := by simp [marked,bit]
    simp only [h0,h1,sub_zero,one_mul]
    change (1-p)*(p-p/r*Z)+(∑ a,p/r*(B a*(p-1-p/r*Z))) ≤ 0
    rw [← Finset.mul_sum,← Finset.sum_mul]
    have hx : 0 ≤ ∑ a,B a := sum_nonneg fun _ _ => bit_nn _
    have hpr : 0 ≤ p / (r:ℝ) := by positivity
    have ey : p / (r:ℝ) * r = p := div_mul_cancel₀ _ (by positivity)
    have hA := mul_le_mul_of_nonneg_left hb (mul_nonneg (sub_nonneg.mpr hp'.le) hpr)
    have hB := mul_nonneg (mul_nonneg hpr hx) (mul_nonneg hpr zn)
    linarith only [hA,hB,congrArg (fun y : ℝ => (1-p)*y) ey]
  · have hn' (a : Label r) : ¬clear S G (update x i a) := by
      intro h
      apply hc
      simpa using clear_cut h i
    simp [bit_no (hn' _)]

theorem site_deficit {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (i : V) (N : Finset V)
    (hi : i ∉ S) (hn : i ∉ N)
    (he : ∀ a b, (a,b) ∈ G → (a=i → b ∈ N) ∧ (b=i → a ∈ N)) :
    avg p (fun x : V → Label r => bit (clear S G x)*(p-marked (x i))) ≤
      (N.card:ℝ)*(p^2/r)*prob p S G r := by
  have h := charge hp hp' hr S G i N hi hn he
  have hpR : 0 ≤ p / (r:ℝ) := by positivity
  have h1 := sum_nonpos (s:=N) (fun j _ => site_payoff hp hp' hr S G j (fun _ => 1)
    (fun _ => zero_le_one))
  have h2 := mul_nonpos_of_nonneg_of_nonpos hpR h1
  unfold prob avg at *
  simp only [mul_one] at h2
  rw [sum_comm (s:=N), Finset.mul_sum] at h2
  have h3 := add_nonpos h h2
  rw [← sum_add_distrib] at h3
  rw [Finset.mul_sum]
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) h3
  intro x _
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have hz : (r:ℝ) ≠ 0 := by positivity
  exact le_of_eq (by field_simp; ring)

/-- A charge for every forced site and every listed neighbor of a free site.
    A simple graph may be supplied using actual neighbor sets. -/
theorem mass_deficit {p η : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (N : V → Finset V)
    (hn : ∀ i, i ∉ N i)
    (he : ∀ i a b, (a,b) ∈ G → (a=i → b ∈ N i) ∧ (b=i → a ∈ N i))
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) (ht : ∑ i,d i = 1) (hm : ∀ i,d i ≤ η) :
    avg p (fun x : V → Label r => bit (clear S G x)*(p-msum d x)) ≤
      η*((S.card:ℝ)*p+(∑ i,((N i).card:ℝ))*(p^2/r))*prob p S G r := by
  have hprob : 0 ≤ prob p S G r := sum_nonneg fun x _ => mul_nonneg
    (prod_nonneg fun _ _ => law_nn hp.le hp'.le _) (bit_nn _)
  let B := fun i => (if i ∈ S then p else 0) + ((N i).card:ℝ)*(p^2/r)
  have hB (i : V) : 0 ≤ B i := by unfold B; split <;> positivity
  have hu (i : V) : avg p (fun x : V → Label r => bit (clear S G x)*(p-marked (x i))) ≤
      B i * prob p S G r := by
    by_cases hi : i ∈ S
    · have h : p ≤ B i := by
        unfold B
        rw [ite_eq_left hi]
        exact le_add_of_nonneg_right (by positivity)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h hprob)
      unfold prob avg
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro x _
      have hn' : 0 ≤ marked (x i) := bit_nn _
      have h0 : 0 ≤ mass p x := prod_nonneg fun _ _ => law_nn hp.le hp'.le _
      linarith only [mul_nonneg (mul_nonneg h0 (bit_nn (clear S G x))) hn']
    simpa [B,hi] using site_deficit hp hp' hr S G i (N i) hi (hn i) (he i)
  have hsum : ∑ i, B i = (S.card:ℝ)*p+(∑ i,((N i).card:ℝ))*(p^2/r) := by
    unfold B
    rw [sum_add_distrib, ← sum_filter,← sum_mul]
    simp
  have eq (x : V → Label r) : (∑ i,d i*(p-marked (x i))) = p-msum d x := by
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,ht,one_mul,msum]
  calc
    _ = ∑ i, d i * avg p (fun x : V → Label r => bit (clear S G x)*(p-marked (x i))) := by
      unfold avg
      simp only [Finset.mul_sum]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun i (x : V → Label r) =>
        d i*(mass p x*(bit (clear S G x)*(p-marked (x i)))))]
      apply sum_congr rfl
      intro x _
      rw [← eq,Finset.mul_sum,Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i,η*(B i*prob p S G r) := by
      apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left (hu i) (hd i)).trans
        (mul_le_mul_of_nonneg_right (hm i) (mul_nonneg (hB i) hprob))
    _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul,hsum,mul_assoc]

/-- Finite marked-mass failure inequality. The standard deviation parameter
    can be set to sqrt(p(1-p)η) on a normalized nonempty input. -/
theorem lower_tail {p η σ v : ℝ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r)
    (S : Finset V) (G : List (V × V)) (N : V → Finset V)
    (hn : ∀ i, i ∉ N i)
    (he : ∀ i a b, (a,b) ∈ G → (a=i → b ∈ N i) ∧ (b=i → a ∈ N i))
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i) (ht : ∑ i,d i = 1) (hm : ∀ i,d i ≤ η)
    (hs : 0 < σ) (hs' : σ^2 = p*(1-p)*η) :
    v * avg p (fun x : V → Label r => bit (clear S G x)*bit (msum d x ≤ p-v)) ≤
      (σ+η*((S.card:ℝ)*p+(∑ i,((N i).card:ℝ))*(p^2/r)))*prob p S G r := by
  have h1 := mass_deficit hp hp' hr S G N hn he d hd ht hm
  have h2 := positive_moment hp hp' hr S G d hd ht hm
  let W := fun x : V → Label r => max (msum d x-p) 0
  have h3 : avg p (fun x : V → Label r => bit (clear S G x)*W x) ≤ σ*prob p S G r := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2*σ by positivity)).mp
    calc
      _ ≤ avg p (fun x : V → Label r => bit (clear S G x)*(W x)^2)+σ^2*prob p S G r := by
        unfold prob avg
        rw [Finset.mul_sum, Finset.mul_sum,← sum_add_distrib]
        apply sum_le_sum
        intro x _
        have hx : 0 ≤ mass p x := prod_nonneg fun _ _ => law_nn hp.le hp'.le _
        linarith only [mul_nonneg (mul_nonneg hx (bit_nn (clear S G x))) (sq_nonneg (W x-σ))]
      _ ≤ _ := by rw [← hs'] at h2;unfold W;linarith only [h2]
  rw [add_mul]
  refine le_trans ?_ (add_le_add h3 h1)
  unfold avg
  rw [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hu : v * bit (msum d x ≤ p-v) ≤ W x + (p-msum d x) := by
    by_cases h : msum d x ≤ p-v
    · rw [bit_yes h]; unfold W; linarith [le_max_right (msum d x-p) 0]
    · rw [bit_no h]; unfold W; linarith [le_max_left (msum d x-p) 0]
  have hx : 0 ≤ mass p x := prod_nonneg fun _ _ => law_nn hp.le hp'.le _
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hx (bit_nn (clear S G x)))]

end Avoidance
#print axioms Avoidance.mass_deficit
#print axioms Avoidance.lower_tail
#print axioms Avoidance.blocked
#print axioms Avoidance.charge
#print axioms Avoidance.site_deficit
#print axioms Avoidance.site_payoff
#print axioms Avoidance.site_moment
#print axioms Avoidance.positive_moment
#print axioms Avoidance.fixed_input
#print axioms Avoidance.graph
#print axioms Avoidance.force
#print axioms Avoidance.insert_edge
#print axioms Avoidance.collision
#print axioms Avoidance.rectangle
#print axioms Avoidance.box
#print axioms Avoidance.scalar
#print axioms Avoidance.resample
