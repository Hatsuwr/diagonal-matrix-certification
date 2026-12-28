module

public import P10.TwoClip

@[expose] public section

/-! Every correct-reference answer with a successful unit phase has a
supporting direction independent of the phase. The angular cap is sharp
when its radius is clipped at the reference-correct amplitude. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {r q : ℕ}
    {B : Matrix I I ℂ} {E s ε b : ℝ} {u z c : ℂ}

theorem disk_angle (hE : 0 ≤ E) (hE' : E < 1) (hmin : 2-E ≤ s)
    (hmax : s ≤ 2) (hclip : s ≤ Real.sqrt (4-E^2)) (hs : 1+E ≤ s)
    (hb : 0 ≤ b) (hc : ‖c‖ ≤ s-b) (hu : ‖u‖=1) (he : c=‖c‖ • u)
    (hz : ‖z‖=1) (hwin : ‖(2*(1-b)) • z-c‖ ≤ E-b) :
    cutoff E s ≤ (z*star u).re := by
  have hb' : b ≤ E := by linarith [norm_nonneg ((2*(1-b)) • z-c)]
  have hp : 0 < 1-b := by linarith
  let y := ‖c‖/(1-b)
  let e := (E-b)/(1-b)
  have hy : y*(1-b) = ‖c‖ := div_mul_cancel₀ _ hp.ne'
  have hy' : 0 < y := by
    have h := (norm_sub_norm_le ((2*(1-b)) • z) c).trans hwin
    rw [norm_smul,hz,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
    exact div_pos (by linarith) hp
  have hco : 2*(1-b) * (y/2) = ‖c‖ := by linarith
  have hn : ‖z-(y/2) • u‖ ≤ e/2 := by
    apply (le_div_iff₀ zero_lt_two).mpr
    apply (le_div_iff₀ hp).mpr
    calc
      _ = ‖(2*(1-b)) • (z-(y/2) • u)‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        ring
      _ = ‖(2*(1-b)) • z-c‖ := by rw [smul_sub,smul_smul,hco,←he]
      _ ≤ E-b := hwin
  have hcut : 4*y*cutoff E s ≤ 4+y^2-e^2 :=
    scaled_cutoff hE hE' hmin hmax hclip hs hb hb' (hy.le.trans hc)
  apply (mul_le_mul_iff_right₀ (show 0 < 4*y by positivity)).mp
  have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [chord_sq hz hu] at hh
  linarith

def limit (E ε : ℝ) := 1+E+ε

theorem clipped_size (hE : 0 ≤ E) (hE' : E < 1) (hε : 0 ≤ ε)
    (hmin : 1 ≤ 2*E+ε) (hclip : limit E ε ≤ Real.sqrt (4-E^2)) :
    Size E ε (limit E ε) := by
  have hsq := Real.sq_sqrt (show 0 ≤ 4-E^2 by nlinarith)
  unfold limit at *
  constructor <;> nlinarith

theorem phase_cap (hij : i ≠ j) (hr : 1 ≤ r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hE' : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2)) (hb : B.rank ≤ r)
    (hwin : B ∈ Game.win (diagR (uniform I)) r ε) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 → B ∈ Game.win (pair i j z) r ε →
      cutoff (ε*q) (limit (ε*q) ε) ≤ (z*star u).re := by
  have hE := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  have hs := clipped_size hE hE' hε hmin hclip
  obtain ⟨b,c,hb₀,_,hc,hd⟩ := reference_disk hij hr hn hb hwin
  obtain ⟨u,hu,he⟩ := unit_factor c
  refine ⟨u,hu,fun z hz hw => ?_⟩
  exact disk_angle hE hE' hs.radius hs.hi hclip (by unfold limit; linarith) hb₀ hc hu he hz
    (hd z hz hw)

theorem clipped_success {T : Finset I} (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T)
    (hr : T.card+1=r) (hn : Fintype.card I=r+q+1)
    (hε : 0 ≤ ε) (hE' : ε*q < 1) (hmin : 1 ≤ 2*(ε*q)+ε)
    (hclip : limit (ε*q) ε ≤ Real.sqrt (4-(ε*q)^2)) (hu : ‖u‖=1) (hz : ‖z‖=1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : cutoff (ε*q) (limit (ε*q) ε) ≤ (z*star u).re) :
    answer i j T (limit (ε*q) ε) u ∈ Game.win (pair i j (t • z)) r ε := by
  have hE := mul_nonneg hε (Nat.cast_nonneg (α := ℝ) q)
  have hs := clipped_size hE hE' hε hmin hclip
  refine orbit_success hij hi hj hr hn hs hu hz ht ht' (chord_le hz hu hE ?_)
  have hp : 0 < limit (ε*q) ε := by linarith [hs.lo]
  have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*limit (ε*q) ε by positivity)
  rw [cutoff_eq hp] at hh
  linarith

end P10.Two
#print axioms P10.Two.disk_angle
#print axioms P10.Two.phase_cap
#print axioms P10.Two.clipped_success
