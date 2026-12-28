module
public import RPC.Subset
@[expose] public section

/-! Uniform transfer from bounded aspect ratios.  The hypotheses are the finite
matrix results and the bounded-aspect existence estimate, stated separately. -/
namespace RPC.Excess
open Filter
noncomputable section

def keep (M : ℕ) (a : ℝ) := 1-a/(M:ℝ)

lemma retain {x y a : ℕ} {M : ℕ} (hM : 0 < M) (hy : 0 < y)
    (h : M*y ≤ M*x+a*y) : keep M a ≤ (x:ℝ)/y := by
  have h' : (M:ℝ)*y ≤ M*(x:ℝ)+a*(y:ℝ) := by exact_mod_cast h
  unfold keep
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith

/-- The smaller problem can be chosen without any subsequence. -/
theorem truncate {r s t M : ℕ} (hs : 0 < s) (ht : 0 < t) (hM : 6 ≤ M)
    (hr' : s ≤ M*r) (ht' : s ≤ M*t) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ a ≤ r ∧ b ≤ t ∧
      s ≤ M*a ∧ a ≤ M^3*s ∧ s ≤ M*b ∧ b ≤ M*s ∧
      m*(a+s+b) ≤ r+s+b ∧
      keep M 1 ≤ (b:ℝ)*(s+t)/((t:ℝ)*(s+b)) ∧
      keep M 4 ≤ (m:ℝ)*(a+s+1)/(r+s+1) := by
  have hm : 0 < M := by omega
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at hr'; omega)
  let b := min t (M*s)
  have bp : 0 < b := lt_min ht (by positivity)
  have bu : b ≤ t := min_le_left _ _
  have bv : b ≤ M*s := min_le_right _ _
  have bl : s ≤ M*b := by
    unfold b
    rcases le_total t (M*s) with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact le_trans (Nat.le_mul_of_pos_left s hm) (Nat.le_mul_of_pos_left _ hm)
  have bf : keep M 1 ≤ (b:ℝ)*(s+t)/((t:ℝ)*(s+b)) := by
    have h : M*(t*(s+b)) ≤ M*(b*(s+t))+1*(t*(s+b)) := by
      unfold b
      rcases le_total t (M*s) with h|h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]
        nlinarith [Nat.zero_le (M*M*s*s)]
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      retain hm (by positivity) h
  by_cases h : r ≤ M^3*s
  · refine ⟨r,b,1,hr,bp,le_rfl,bu,hr',h,bl,bv,by simp,bf,?_⟩
    have hr1 : (0:ℝ) < r+s+1 := by positivity
    simp only [Nat.cast_one,one_mul,div_self hr1.ne',keep]
    exact sub_le_self _ (by positivity)
  let a := M^2*s
  let d := a+s+b
  let N := r+s+b
  let m := N/d
  have am : M*a = M^3*s := by unfold a; ring
  have al : s ≤ a := Nat.le_mul_of_pos_left _ (by positivity)
  have ar : a ≤ M*a := Nat.le_mul_of_pos_left _ hm
  have au : M*a ≤ r := by omega
  have ab : M*b ≤ a := by
    calc M*b ≤ M*(M*s) := Nat.mul_le_mul_left _ bv
         _ = a := by unfold a; ring
  have da : d ≤ 3*a := by
    have : b ≤ M*b := Nat.le_mul_of_pos_left _ hm
    unfold d
    omega
  have dl : 0 < d := by omega
  have mu : m*d ≤ N := Nat.div_mul_le_self _ _
  have ml : N < m*d+d := by
    have L := Nat.mod_lt N dl
    have E := Nat.div_add_mod N d
    rw [mul_comm d] at E
    unfold m
    omega
  refine ⟨a,b,m,by omega,bp,by omega,bu,by omega,by omega,bl,bv,mu,bf,?_⟩
  have loss1 : M*d ≤ 3*r := by
    calc M*d ≤ M*(3*a) := Nat.mul_le_mul_left _ da
         _ = 3*(M*a) := by ring
         _ ≤ 3*r := Nat.mul_le_mul_left _ au
  have h1 : r+s+1 ≤ m*d+d := by unfold N at ml; omega
  have loss : M*(r+s+1) ≤ M*(m*(a+s+1))+4*(r+s+1) := by
    have u := Nat.mul_le_mul_left M h1
    unfold d at u loss1
    have hh := Nat.mul_le_mul_left m ab
    have zz : m*a ≤ r+s+1 := by
      have hb : 1 ≤ m := (Nat.le_div_iff_mul_le dl).mpr (by unfold d N; omega)
      have : b ≤ m*b := Nat.le_mul_of_pos_left _ hb
      unfold d N at mu
      nlinarith
    nlinarith only [u,loss1,hh,zz,Nat.zero_le (M*m), Nat.zero_le s]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    retain hm (by positivity) loss

abbrev Ratios := ℕ → ℕ → ℕ → ℝ

/-- Normalization by t(r+s+1)/((s+t)(s+1)) is already included in ρ. -/
structure Bounds (ρ : Ratios) : Prop where
  upper : ∀ r s t, 0 < r → 0 < s → 0 < t → ρ r s t ≤ 1
  base : ∀ r s t : ℕ, 0 < r → 0 < s → 0 < t →
    1-(r:ℝ)*(t-1)/(((s:ℝ)+t)*(r+s+1)) ≤ ρ r s t
  lift : ∀ r s t a b m : ℕ, 0 < a → 0 < b → 0 < s → a ≤ r → b ≤ t →
    m*(a+s+b) ≤ r+s+b →
    ρ a s b * ((b:ℝ)*(s+t)/((t:ℝ)*(s+b))) *
      ((m:ℝ)*(a+s+1)/(r+s+1)) ≤ ρ r s t

def Core (ρ : Ratios) := ∀ M : ℕ, 6 ≤ M →
  ∀ᶠ s : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b →
    s ≤ M*a → a ≤ M^3*s → s ≤ M*b → b ≤ M*s → keep M 1 ≤ ρ a s b

lemma edge {r s t M : ℕ} (hs : 0 < s) (ht : 0 < t) (hm : 0 < M)
    (h : M*r < s ∨ M*t < s) :
    keep M 6 ≤ 1-(r:ℝ)*(t-1)/(((s:ℝ)+t)*(r+s+1)) := by
  unfold keep
  apply sub_le_sub_left
  have h' : (M:ℝ)*r < s ∨ (M:ℝ)*t < s := by exact_mod_cast h
  have aux : (M:ℝ)*r*t ≤ ((s:ℝ)+t)*(r+s+1) := by
    rcases h' with h'|h'
    · have u := mul_le_mul_of_nonneg_right h'.le (Nat.cast_nonneg (α:=ℝ) t)
      nlinarith [Nat.cast_nonneg (α:=ℝ) r, Nat.cast_nonneg (α:=ℝ) s,
        Nat.cast_nonneg (α:=ℝ) t]
    · have u := mul_le_mul_of_nonneg_right h'.le (Nat.cast_nonneg (α:=ℝ) r)
      nlinarith [Nat.cast_nonneg (α:=ℝ) r, Nat.cast_nonneg (α:=ℝ) s,
        Nat.cast_nonneg (α:=ℝ) t]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [aux,show (0:ℝ) ≤ M*(r:ℝ) by positivity,
    show (0:ℝ) ≤ ((s:ℝ)+t)*(r+s+1) by positivity]

lemma combine {x y z : ℝ} {M : ℕ} (hm : 6 ≤ M)
    (hx : keep M 1 ≤ x) (hy : keep M 1 ≤ y) (hz : keep M 4 ≤ z) :
    keep M 6 ≤ x*y*z := by
  have h : (6:ℝ) ≤ M := by exact_mod_cast hm
  have mp : (0:ℝ) < M := by linarith
  have h1 : 0 ≤ keep M 1 := by unfold keep; rw [sub_nonneg,div_le_iff₀ mp]; linarith
  have h2 : 0 ≤ keep M 4 := by unfold keep; rw [sub_nonneg,div_le_iff₀ mp]; linarith
  refine le_trans (b := keep M 1 * keep M 1 * keep M 4) ?_
    (mul_le_mul (mul_le_mul hx hy h1 (h1.trans hx)) hz h2
      (mul_nonneg (h1.trans hx) (h1.trans hy)))
  unfold keep
  field_simp
  linarith

theorem uniform_transfer {ρ : Ratios} (hb : Bounds ρ) (hc : Core ρ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop, ∀ r t : ℕ, 0 < r → 0 < t →
      |ρ r s t-1| < ε := by
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (max 6 (6/ε))
  have hm : 6 ≤ M := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hM).le
  have mp : 0 < M := by omega
  have hε' : 6/(M:ℝ) < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hM)
  filter_upwards [hc M hm,eventually_gt_atTop 0] with s core hs
  intro r t hr ht
  have low : keep M 6 ≤ ρ r s t := by
    by_cases h : M*r < s ∨ M*t < s
    · exact (edge hs ht mp h).trans (hb.base r s t hr hs ht)
    obtain ⟨a,b,m,ha,htb,ar,bt,al,au,bl,bu,hfit,hT,hR⟩ :=
      truncate (r:=r) hs ht hm (by omega) (by omega)
    exact (combine hm (core a b ha htb al au bl bu) hT hR).trans
      (hb.lift r s t a b m ha htb hs ar bt hfit)
  unfold keep at low
  rw [abs_lt]
  constructor <;> linarith [hb.upper r s t hr hs ht]

end
end RPC.Excess
