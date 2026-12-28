module

public import P10.TwoGuess

@[expose] public section

/-! Sufficient orbit conditions and the two phase parameters. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

structure Size (E ε s : ℝ) : Prop where
  lo : 1 ≤ s
  hi : s ≤ 2
  radius : 2-E ≤ s
  ref : s ≤ 1+E+ε

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {T : Finset I}
    {r q : ℕ} {s t E ε : ℝ} {z u : ℂ}

theorem complex_size (hE : 0 ≤ E) (hE' : E < 1) (h : Real.sqrt (4-E^2) ≤ 1+E+ε) :
    Size E ε (Real.sqrt (4-E^2)) := by
  have hs := Real.sq_sqrt (show 0 ≤ 4-E^2 by nlinarith)
  have hn := Real.sqrt_nonneg (4-E^2)
  refine ⟨?_,?_,?_,h⟩ <;> nlinarith

theorem real_size (hE : 0 ≤ E) (hE' : E < 1) (h : 1 ≤ 2*E+ε) :
    Size E ε (2-E) := by
  constructor <;> linarith

theorem reference_loss (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) (hr : T.card+1=r)
    (hn : Fintype.card I=r+q+1) (hs : Size (ε*q) ε s) (hu : ‖u‖=1) :
    traceNorm (raw (plane i j) 0-guess (plane i j) T s u) ≤ (1+ε)*(q+1) := by
  have ha : |1-s/2| ≤ s/2 := abs_le.mpr ⟨by linarith,by linarith [hs.lo]⟩
  have hb : ‖(0:ℂ)-(s/2) • u‖ ≤ s/2 := by
    rw [zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,hu,mul_one,
      abs_of_nonneg (show 0 ≤ s/2 by linarith [hs.lo])]
  refine (guess_loss (plane_iso hij) (axes_zero hi hj) hr hn ha hb).trans ?_
  linarith [hs.ref]

theorem reference_win (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) (hr : T.card+1=r)
    (hn : Fintype.card I=r+q+1) (hs : Size (ε*q) ε s) (hu : ‖u‖=1) :
    answer i j T s u ∈ Game.win (diagR (uniform I)) r ε := by
  have hr' : 1 ≤ r := by omega
  have h := reference_loss hij hi hj hr hn hs hu
  change traceNorm _ ≤ _
  rw [←pair_zero i j,pair_tail hij hr' hn (by simp),norm_zero,sub_zero,pair,answer,
    ←smul_sub,trace_smul (level_pos hij).le]
  exact (mul_le_mul_of_nonneg_left h (level_pos hij).le).trans_eq (by ring)

theorem answer_feasible (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) (hr : T.card+1=r)
    (hn : Fintype.card I=r+q+1) (hε : 0 ≤ ε) (hs : Size (ε*q) ε s) (hu : ‖u‖=1)
    (correct : Prop) :
    answer i j T s u ∈ Game.feasible (diagR (uniform I)) r r ε correct := by
  have hw := reference_win hij hi hj hr hn hs hu
  have hnorm := pair_norm hij (z := 0) (by simp)
  rw [pair_zero] at hnorm
  exact ⟨⟨answer_rank hij hi hj hr s hu,Game.win_bounded hnorm.le hε hw⟩,fun _ => hw⟩

theorem orbit_success (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) (hr : T.card+1=r)
    (hn : Fintype.card I=r+q+1) (hs : Size (ε*q) ε s)
    (hu : ‖u‖=1) (hz : ‖z‖=1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : ‖z-(s/2) • u‖ ≤ ε*q/2) :
    answer i j T s u ∈ Game.win (pair i j (t • z)) r ε := by
  have hr' : 1 ≤ r := by omega
  have ha : |1-s/2| ≤ ε*q/2 :=
    abs_le.mpr ⟨by linarith [hs.hi,hs.radius],by linarith [hs.radius]⟩
  have h₁ := guess_loss (plane_iso hij) (axes_zero hi hj) hr hn ha hd
  have h₀ := reference_loss hij hi hj hr hn hs hu
  have he : ‖t • z‖ = t := by
    rw [norm_smul,hz,mul_one,Real.norm_eq_abs,abs_of_nonneg ht]
  change traceNorm _ ≤ _
  rw [pair_tail hij hr' hn (he.le.trans ht'),he,pair,answer,←smul_sub,
    trace_smul (level_pos hij).le,mul_left_comm (1+ε),raw_segment]
  apply mul_le_mul_of_nonneg_left _ (level_pos hij).le
  refine (segment_loss _ _ _ ht ht').trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left h₁ ht)).trans_eq (by ring)

theorem complex_success (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) (hr : T.card+1=r)
    (hn : Fintype.card I=r+q+1) (hE : 0 ≤ ε*q) (hE' : ε*q < 1)
    (hs : Real.sqrt (4-(ε*q)^2) ≤ 1+ε*q+ε)
    (hu : ‖u‖=1) (hz : ‖z‖=1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : Real.sqrt (4-(ε*q)^2)/2 ≤ (z*star u).re) :
    answer i j T (Real.sqrt (4-(ε*q)^2)) u ∈ Game.win (pair i j (t • z)) r ε := by
  refine orbit_success hij hi hj hr hn (complex_size hE hE' hs) hu hz ht ht'
    (chord_le hz hu hE ?_)
  have hp : 0 ≤ 4-(ε*q)^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (4-(ε*q)^2))
  nlinarith [Real.sq_sqrt hp]

theorem real_success (hij : i ≠ j) (hi : i ∉ T) (hj : j ∉ T) (hr : T.card+1=r)
    (hn : Fintype.card I=r+q+1) (hE : 0 ≤ ε*q) (hE' : ε*q < 1)
    (hs : 1 ≤ 2*(ε*q)+ε) (hu : ‖u‖=1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    answer i j T (2-ε*q) u ∈ Game.win (pair i j (t • u)) r ε := by
  refine orbit_success hij hi hj hr hn (real_size hE hE' hs) hu hu ht ht' ?_
  rw [show u - ((2-ε*q)/2) • u = (ε*q/2) • u by
    rw [show ε*q/2 = 1-(2-ε*q)/2 by ring,sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,hu,mul_one,abs_of_nonneg (by positivity)]

end P10.Two
#print axioms P10.Two.answer_feasible
#print axioms P10.Two.orbit_success
#print axioms P10.Two.complex_success
#print axioms P10.Two.real_success
