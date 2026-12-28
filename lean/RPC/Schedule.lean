module
public import RPC.Inverse
@[expose] public section
/-! Backward support using exact one-step tangents. A single estimate
carries a whole family of power minorants, including the one used after
the last step has been taken. -/
namespace RPC.Schedule
open Proof Matrix Real Finset Block
open scoped ComplexOrder
noncomputable section
variable {n r k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {x τ d D : ℝ}

def area (r k : ℕ) (b : ℝ → ℝ) := ∑ i ∈ range k, b (((i:ℝ)+1)/r)

def base (r k : ℕ) (b : ℝ → ℝ) (τ : ℝ) := τ^k*exp (area r k b)

lemma move (hA : A.PosSemidef) (hr : 2 ≤ r) (ht : 0 < τ)
    (ht' : tailEigenvalueSum A hA.1 r = τ) {y e d : ℝ}
    (hy : 2 ≤ y) (he : y ≤ e) (heq : y = e - (e-1)^2/((r:ℝ)*e))
    {g : ℝ → ℝ} (h : Lower A k (ray τ y d) g) :
    Lower A (k+1) (ray τ e (liftSlope r d y e))
      (fun x => g x * max 0 (ray τ e (liftSlope r d y e) x)) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hp,hp'⟩ := bounds hr' (hy.trans he)
  have hh : 0 < p r e := by linarith
  let c := √(p r e)⁻¹
  have hc : 1 ≤ c := Real.one_le_sqrt.mpr ((one_le_inv₀ hh).mpr hp')
  have hc2 : c^2 = (p r e)⁻¹ := Real.sq_sqrt (inv_pos.mpr hh).le
  let a := 2*e/(e+1)*τ
  have he' : 1 < e := by linarith
  have hs : Step A a c := tangent_step hA (by omega) ht ht' he' rfl hc
    (by change c^2*p r e ≤ 1;rw [hc2,inv_mul_cancel₀ hh.ne'])
  have hpos : 0 < e := by linarith
  have h' := h.stretch (show 0 ≤ a by unfold a;positivity)
    hc hs 1 1 le_rfl
  unfold group at h'
  simp only [Nat.one_add, pow_one, show 1+1 = 2 by rfl,hc2] at h'
  unfold a at h'
  simp_rw [affine hr' hy he ht heq] at h'
  exact h'

lemma factor_bound (ht : 0 < τ) (hd : 0 ≤ d) (hd' : d ≤ D) (hD : 0 < D)
    (hx : 0 < 1+D*(x/τ-2)) {v y : ℝ} (hv : exp v ≤ y) :
    (1+D*(x/τ-2))^(d/D)*(τ*exp v) ≤ max 0 (ray τ y d x) := by
  have hh := rpow_one_add_le_one_add_mul_self (s:=D*(x/τ-2)) (by linarith)
    (div_nonneg hd hD.le) ((div_le_one hD).mpr hd')
  rw [← mul_assoc,div_mul_cancel₀ _ hD.ne'] at hh
  have hn := (rpow_pos_of_pos hx (d/D)).le
  refine le_trans ?_ (le_max_right _ _)
  unfold ray
  rw [mul_comm (y*τ),mul_comm y τ]
  exact mul_le_mul hh (mul_le_mul_of_nonneg_left hv ht.le) (by positivity) (hn.trans hh)

theorem support (hA : A.PosSemidef) (hr : 2 ≤ r) (ht : 0 < τ)
    (ht' : tailEigenvalueSum A hA.1 r = τ)
    (b : ℝ → ℝ) (hb : ∀ e t, 2 ≤ e → t-1 ≤ F (e-1) → b t ≤ log e) (k : ℕ) :
    ∃ (y d s : ℝ) (g : ℝ → ℝ), 2 ≤ y ∧ (k:ℝ)/r-1 ≤ F (y-1) ∧
      1/2 ≤ d ∧ (k:ℝ)/2 ≤ s ∧ (1 ≤ k → d ≤ s) ∧ (2 ≤ k → d ≤ 3/4*s) ∧
      Lower A k (ray τ y d) g ∧
      ∀ D x : ℝ, d ≤ D → 0 < 1+D*(x/τ-2) →
        (1+D*(x/τ-2))^(s/D)*base r k b τ ≤ g x := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  induction k with
  | zero =>
    have hi : ray τ 2 (1/2) = id := by funext x;unfold ray;rw [id_eq];field_simp;ring
    refine ⟨2,1/2,0,fun _ => 1,le_rfl,?_,le_rfl,?_,by omega,by omega,hi.symm ▸ start A,?_⟩
    · norm_num [F]
    · norm_num
    · simp [base,area]
  | succ k ih =>
    obtain ⟨y,d,s,g,hy,hc,hd,hs,hs',_,hg,hw⟩ := ih
    obtain ⟨e,he,heq⟩ := solve hr' hy
    have hy' := hy.trans he
    have hc' := clock_next hr' hy he heq hc
    obtain ⟨hu,hv⟩ := slope_bounds hr' hy he heq (show 0 < d by linarith)
    let u := liftSlope r d y e
    change d ≤ u at hu
    change u ≤ 2*d at hv
    have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    refine ⟨e,u,s+u,_,hy',hc',hd.trans hu,?_,fun _ => le_add_of_nonneg_left hs0,?_,
      move hA hr ht ht' hy he heq hg,?_⟩
    · push_cast;linarith
    · intro hk;linarith [hs' (by omega)]
    intro D x hD hx
    have hD' : 0 < D := by linarith
    have he' : exp (b (((k:ℝ)+1)/r)) ≤ e :=
      (Real.le_log_iff_exp_le (by linarith)).mp (hb _ _ hy' (by simpa using hc'))
    have h1 := hw D x (hu.trans hD) hx
    have h2 := factor_bound ht (by linarith : 0 ≤ u) hD hD' hx he'
    have h0 : 0 ≤ (1+D*(x/τ-2))^(u/D) * (τ*exp (b (((k:ℝ)+1)/r))) :=
      mul_nonneg (rpow_pos_of_pos hx _).le (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul h1 h2 h0 (hg.nn x))
    rw [add_div,Real.rpow_add hx]
    unfold base area
    rw [sum_range_succ,exp_add,pow_succ]
    ring
end
end RPC.Schedule
