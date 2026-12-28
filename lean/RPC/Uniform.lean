module
public import RPC.Flat
@[expose] public section
/-! The deterministic lower bound and the uniform theorem for the actual
PSD column problem, reduced to just one bounded-aspect existence input. -/
namespace RPC.Selection
open Matrix Proof Finset Filter
open scoped ComplexOrder
noncomputable section
variable {r s t : ℕ}

theorem deterministic (r s : ℕ) (ht : 0 < t) :
    (t:ℝ)*((r:ℝ)+s+t)/((s:ℝ)+t)^2 ≤ W r s t := by
  let n := r+s+t
  let h := s+t
  have hn : 0 < n := by unfold n; omega
  have hh : 0 < h := by unfold h; omega
  obtain ⟨V,hv,hd⟩ := flat_frame hn (show h ≤ n by unfold h n; omega)
  let L := (t:ℝ)/(h/(n:ℝ))
  have hL : 0 ≤ L := by unfold L; positivity
  have hmain : L ≤ W r s t * h := by
    apply ridge_limit
    intro z hz
    obtain ⟨A,hA,hsmall,hall⟩ := Lift.realize (r:=r) (k:=r+s) (H:=∅) hv (fun _ => one_pos)
      (flat_strong hd hn hh t) hL hz (by simp [h,n,Nat.add_assoc]) rfl
    have hs : tailEigenvalueSum A hA.1 r ≤ h := by simpa using hsmall
    exact (pd_floor hA ht ((hard_iff hA (Nat.le_add_right _ _)).mpr hall)).trans
      (mul_le_mul_of_nonneg_left hs (nonneg r s ht))
  apply (le_trans _ ((div_le_iff₀ (by positivity : (0:ℝ) < h)).mpr hmain))
  apply le_of_eq
  unfold L h n
  push_cast
  field_simp

theorem baseline (r s : ℕ) (ht : 0 < t) :
    1-(r:ℝ)*(t-1)/(((s:ℝ)+t)*(r+s+1)) ≤ ratio r s t := by
  rw [ratio,le_div_iff₀ (pos_U _ _ ht)]
  refine le_trans ?_ (deterministic r s ht)
  apply le_of_eq
  unfold U
  field_simp
  ring

theorem finite_bounds : Excess.Bounds ratio where
  upper r s _ _ _ ht := (div_le_one (pos_U _ _ ht)).mpr (upper r s ht)
  base r s _ _ _ ht := baseline r s ht
  lift _ _ _ _ _ _ _ hb _ hr ht hfit := lift_ratio hb hr ht hfit

theorem uniform (hc : Excess.Core ratio) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℕ in atTop, ∀ r t : ℕ, 0 < r → 0 < t →
      |W r s t / U r s t-1| < ε :=
  Excess.uniform_transfer finite_bounds hc

theorem one_omission (r s : ℕ) : W r s 1 = U r s 1 := by
  have h : 1 ≤ ratio r s 1 := by simpa using baseline r s (t:=1) one_pos
  exact le_antisymm (upper _ _ one_pos) ((one_le_div (pos_U _ _ one_pos)).mp h)

theorem zero_excess (r : ℕ) (ht : 0 < t) : W r 0 t = U r 0 t := by
  have h := amplify (s:=0) (r:=r) (a:=r) (m:=1) (b:=1) one_pos le_rfl ht (by simp)
  rw [one_omission,Nat.cast_one,one_mul] at h
  refine le_antisymm (upper _ _ ht) (le_trans (le_of_eq ?_) h)
  unfold U
  push_cast
  field_simp
  ring
end
end RPC.Selection
