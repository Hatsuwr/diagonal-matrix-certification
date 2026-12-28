module

public import P10.TwoDiskContract

@[expose] public section

/-! Clipped orbit geometry. Correct reference issuance restricts the
center of the disk obtained from an arbitrary low-rank answer. This
changes the optimal complex success arc below the unconstrained phase
threshold. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge P10.Zero
open scoped Classical ComplexOrder
namespace P10.Two

def cutoff (E s : ℝ) := (4+s^2-E^2)/(4*s)

variable {E ε s b y e : ℝ}

theorem cutoff_eq (hs : 0 < s) (E : ℝ) :
    4*s*cutoff E s = 4+s^2-E^2 := by
  unfold cutoff
  rw [mul_comm,div_mul_cancel₀ _ (by positivity)]

theorem cutoff_nonneg (hE : 0 ≤ E) (hE' : E < 1) (hs : 0 ≤ s) :
    0 ≤ cutoff E s := div_nonneg (by nlinarith [sq_nonneg s]) (by positivity)

theorem cutoff_le (hE : E < 1) (hmin : 2-E ≤ s) (hmax : s ≤ 2) :
    cutoff E s ≤ 1 :=
  (div_le_iff₀ (by linarith : 0 < 4*s)).mpr (by nlinarith)

theorem cutoff_high (hE : 0 ≤ E) (hE' : E < 1) (hmin : 2-E ≤ s)
    (hclip : s ≤ Real.sqrt (4-E^2)) :
    2*s ≤ 4*cutoff E s := by
  have hp : 0 < s := by linarith
  have ht : s^2 ≤ 4-E^2 :=
    (pow_le_pow_left₀ hp.le hclip 2).trans_eq (Real.sq_sqrt (by nlinarith))
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith [cutoff_eq hp E]

theorem cutoff_scalar (hE : 0 ≤ E) (hE' : E < 1) (hmin : 2-E ≤ s)
    (hmax : s ≤ 2) (hclip : s ≤ Real.sqrt (4-E^2)) (hs : 1+E ≤ s)
    (he : 0 ≤ e) (he' : e ≤ E)
    (hstrip : (s-1)*e + (1-E)*y ≤ (s-1)*E + (1-E)*s) :
    4*y*cutoff E s ≤ 4+y^2-e^2 := by
  have hp : 0 < s := by linarith
  have heq := cutoff_eq hp E
  have hc := cutoff_le hE' hmin hmax
  rcases le_total y s with h|h
  · have ht := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 4*cutoff E s-s-y by linarith [cutoff_high hE hE' hmin hclip])
    nlinarith
  let a := s-1
  let d := 1-E
  have ha : 0 < a := by unfold a; linarith
  have hd : 0 < d := by unfold d; linarith
  let t := (y-s)/a
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) ha.le
  have hy : y=s+a*t := by
    unfold t
    rw [mul_comm,div_mul_cancel₀ _ ha.ne']
    ring
  have he'' : e ≤ E-d*t := by
    apply (mul_le_mul_iff_right₀ ha).mp
    change a*e+d*y ≤ a*E+d*s at hstrip
    rw [hy] at hstrip
    linarith
  have h₁ : 0 ≤ a^2-d^2 := by unfold a d; nlinarith
  have h₂ : 0 ≤ a*(s-2)+E*d := by
    have h₀ := mul_nonneg (show 0 ≤ s+E-2 by linarith) (show 0 ≤ s-1-E by linarith)
    unfold a d
    linarith
  have hb : 0 ≤ (y-s)*(y+s-4*cutoff E s) + E^2-e^2 := by
    calc
      0 ≤ t*((a^2-d^2)*t+2*(a*(s-2)+E*d)) := by positivity
      _ = (y-s)*(y+s-4) + E^2-(E-d*t)^2 := by rw [hy]; ring
      _ ≤ (y-s)*(y+s-4*cutoff E s) + E^2-e^2 := by
        have h₃ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hc)
        nlinarith
  linarith

theorem scaled_cutoff (hE : 0 ≤ E) (hE' : E < 1) (hmin : 2-E ≤ s)
    (hmax : s ≤ 2) (hclip : s ≤ Real.sqrt (4-E^2)) (hs : 1+E ≤ s)
    (hb : 0 ≤ b) (hb' : b ≤ E) (hy : y*(1-b) ≤ s-b) :
    4*y*cutoff E s ≤ 4+y^2-((E-b)/(1-b))^2 := by
  have hp : 0 < 1-b := by linarith
  have he : 0 ≤ (E-b)/(1-b) := div_nonneg (by linarith) hp.le
  have he' : (E-b)/(1-b) ≤ E :=
    (div_le_iff₀ hp).mpr (by nlinarith)
  refine cutoff_scalar hE hE' hmin hmax hclip hs he he' ?_
  apply (mul_le_mul_iff_left₀ hp).mp
  have h := mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-E by linarith)
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
  linarith

end P10.Two
#print axioms P10.Two.cutoff_scalar
#print axioms P10.Two.scaled_cutoff
