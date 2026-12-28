module
public import RPC.Many
@[expose] public section
/-! Backward bounds for means and products with a different drift tangent
in each time interval. The starting residual and offset are arbitrary. -/
namespace RPC.Block
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n k r j : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {f g : ℝ → ℝ} {a c τ p : ℝ}

def line (a v x : ℝ) := a+v*(x-a)

def group (a v : ℝ) (j : ℕ) (f g : ℝ → ℝ) (x : ℝ) :=
  g x * (max 0 (line a v (f x)))^j

structure Lower (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (f g : ℝ → ℝ) : Prop where
  mono : Monotone f
  cv : ConvexOn ℝ Set.univ f
  monoG : Monotone g
  cvG : ConvexOn ℝ Set.univ g
  nn : ∀ x, 0 ≤ g x
  earlier : ∀ {R}, R.PosSemidef → (A-R).PosSemidef → ∀ j,
    f (expectedResidualTrace (j+k) R) ≤ expectedResidualTrace j R
  paths : ∀ {R}, R.PosSemidef → (A-R).PosSemidef →
    g (expectedResidualTrace k R) ≤ pathCost (fun _ => 1) k R

theorem start (A : Matrix (Fin n) (Fin n) ℂ) : Lower A 0 id (fun _ => 1) :=
  ⟨monotone_id,convexOn_id convex_univ,monotone_const,convexOn_const _ convex_univ,
    fun _ => zero_le_one,fun _ _ _ => le_rfl, fun _ _ => le_rfl⟩

lemma Lower.line_shape (h : Lower A k f g) (a : ℝ) (hc : 0 ≤ c) :
    Monotone (fun x => line a c (f x)) ∧ ConvexOn ℝ Set.univ (fun x => line a c (f x)) := by
  constructor
  · exact fun _ _ hx => add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub (h.mono hx) le_rfl) hc)
  refine ⟨convex_univ,?_⟩
  intro x hx y hy u v hu hv huv
  have hh := h.cv.2 hx hy hu hv huv
  simp only [smul_eq_mul,line] at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh hc,congrArg (fun z : ℝ => z*(a-c*a)) huv]

lemma Lower.group_shape (h : Lower A k f g) (a : ℝ) (hc : 0 ≤ c) (j : ℕ) :
    Monotone (group a c j f g) ∧ ConvexOn ℝ Set.univ (group a c j f g) ∧
    ∀ x, 0 ≤ group a c j f g x := by
  obtain ⟨hm,hv⟩ := h.line_shape a hc
  let w := fun x => max 0 (line a c (f x))
  let u := fun x => w x ^ j
  have hw (x) : 0 ≤ w x := le_max_left _ _
  have hu (x) : 0 ≤ u x := pow_nonneg (hw x) _
  have he : Monotone u := fun x y hxy =>
    pow_le_pow_left₀ (hw x) (max_le_max le_rfl (hm hxy)) _
  have hcv : ConvexOn ℝ Set.univ w := (convexOn_const 0 convex_univ).sup hv
  have hcv' : ConvexOn ℝ Set.univ u := hcv.pow (fun x _ => hw x) j
  exact ⟨h.monoG.mul he h.nn hu, h.cvG.mul hcv' (fun x _ => h.nn x) (fun x _ => hu x)
    ((h.monoG.monotoneOn _).monovaryOn (he.monotoneOn _)),fun x => mul_nonneg (h.nn x) (hu x)⟩

def Step (A : Matrix (Fin n) (Fin n) ℂ) (a c : ℝ) := ∀ {R : Matrix (Fin n) (Fin n) ℂ},
  R.PosSemidef → (A-R).PosSemidef → ∀ j,
    line a (c^2) (expectedResidualTrace (j+1) R) ≤ expectedResidualTrace j R

lemma Lower.earlier_line (h : Lower A k f g) (hs : Step A a c)
    (hR : R.PosSemidef) (hAR : (A-R).PosSemidef) (j i : ℕ) :
    line a (c^(2*j)) (f (expectedResidualTrace (i+(j+k)) R)) ≤ expectedResidualTrace i R := by
  induction j generalizing i with
  | zero => simpa [line] using h.earlier hR hAR i
  | succ j ih =>
    have hh := ih (i+1)
    rw [show i+1+(j+k)=i+(j+1+k) by omega] at hh
    refine le_trans ?_ (hs hR hAR i)
    rw [Nat.mul_succ,pow_add]
    unfold line at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg c)]

lemma product_step (ha : 0 ≤ a) (hc : 1 ≤ c) (j : ℕ) {o : ℕ} (ho : o ≤ 1) (x T : ℝ)
    (ht : 0 ≤ T) (hx : x ≤ T) (hy : line a (c^(2*(j+1))) x ≤ T) :
    (max 0 (line a (c^(j+o+1)) x))^(j+1) ≤ T*(max 0 (line a (c^(j+o)) x))^j := by
  have hc0 : 0 < c := by linarith
  rcases le_total x a with h|h
  · have h1 : line a (c^(j+o+1)) x ≤ T := by
      unfold line
      linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hc (n:=j+o+1)) (sub_nonneg.mpr h)]
    have h2 : line a (c^(j+o+1)) x ≤ line a (c^(j+o)) x :=
      add_le_add le_rfl (mul_le_mul_of_nonpos_right (pow_le_pow_right₀ hc (by omega)) (sub_nonpos.mpr h))
    rw [pow_succ']
    exact mul_le_mul (max_le ht h1) (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl h2) _)
      (pow_nonneg (le_max_left _ _) _) ht
  have hp : 0 ≤ x-a := sub_nonneg.mpr h
  have hpow : a+c^(j+1)*(c^(j+o)*(x-a)) ≤ T := by
    rw [← mul_assoc,← pow_add]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc
      (by omega : j+1+(j+o) ≤ 2*(j+1))) hp)).trans hy
  unfold line
  rw [max_eq_right (by positivity),max_eq_right (by positivity),pow_succ' c (j+o),mul_assoc]
  exact (power_interpolate ha (by positivity : 0 ≤ c^(j+o)*(x-a)) hc j).trans
    (mul_le_mul_of_nonneg_right hpow (by positivity))

theorem Lower.stretch (h : Lower A k f g) (ha : 0 ≤ a) (hc : 1 ≤ c)
    (hs : Step A a c) (j o : ℕ) (ho : o ≤ 1) :
    Lower A (j+k) (fun x => line a ((c^j)^2) (f x)) (group a (c^(j+o)) j f g) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨hm,hv⟩ := h.line_shape a (sq_nonneg (c^j))
  obtain ⟨hg,hg',hn⟩ := h.group_shape a (pow_nonneg hc0.le (j+o)) j
  refine ⟨hm,hv,hg,hg',hn,?_,?_⟩
  · intro R hR hAR i
    rw [← pow_mul,mul_comm j]
    exact h.earlier_line hs hR hAR j i
  clear hm hv hg hg' hn
  induction j with
  | zero =>
    intro R hR hAR
    simpa [group] using h.paths hR hAR
  | succ j ih =>
    intro R hR hAR
    let X := expectedResidualTrace (j+1+k) R
    let H := group a (c^(j+o)) j f g
    let T := (trace R).re
    have ht : 0 ≤ T := re_trace_nonneg hR
    have hx : f X ≤ T := (h.earlier hR hAR (j+1)).trans
      (expectedResidualTrace_antitone hR (show 0 ≤ j+1 by omega))
    have hy : line a (c^(2*(j+1))) (f X) ≤ T := by
      simpa only [zero_add,expectedResidualTrace.eq_1] using h.earlier_line hs hR hAR (j+1) 0
    have hu : group a (c^(j+1+o)) (j+1) f g X ≤ T * H X := by
      unfold H group
      rw [mul_left_comm T,show j+1+o=j+o+1 by omega]
      exact mul_le_mul_of_nonneg_left (product_step ha hc j ho (f X) T ht hx hy) (h.nn _)
    refine hu.trans ?_
    rw [show j+1+k=j+k+1 by omega,pathCost]
    by_cases hne : R=0
    · have hz : T=0 := by simp [T,hne]
      change T*_ ≤ T*_
      rw [hz,zero_mul,zero_mul]
    let w := fun i => (R i i).re/(trace R).re
    let z := fun i => expectedResidualTrace (j+k) (pivotStep R i)
    have hw : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ w i :=
      fun i _ => div_nonneg (re_diag_nonneg hR i) ht
    have hw' : ∑ i, w i = 1 := sum_weight_eq_one hR hne
    have hX : X = ∑ i, w i*z i := by
      unfold X; rw [show j+1+k=j+k+1 by omega,expectedResidualTrace.eq_2,ite_eq_right hne]
    have hcv : ConvexOn ℝ Set.univ H := (h.group_shape a (pow_nonneg hc0.le (j+o)) j).2.1
    have hmean := hcv.map_sum_le hw hw' (p:=z) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul,← hX] at hmean
    refine mul_le_mul_of_nonneg_left (hmean.trans (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left ?_ (hw i hi))) ht
    apply ih (pivotStep_posSemidef hR i)
    rw [show A-pivotStep R i=(A-R)+(R-pivotStep R i) by abel]
    exact hAR.add (sub_pivotStep_posSemidef hR i)

theorem Lower.extend (h : Lower A k f g) (ha : 0 ≤ a) (hc : 1 ≤ c)
    (hs : Step A a c) (j : ℕ) :
    Lower A (j+k) (fun x => line a ((c^j)^2) (f x)) (group a (c^j) j f g) :=
  h.stretch ha hc hs j 0 (by omega)
end
end RPC.Block
