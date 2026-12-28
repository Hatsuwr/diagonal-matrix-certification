module
public import RPC.Joint
@[expose] public section
/-! Combine the third power of the degree term with each factor of
the upper Gaussian integral before multiplying them. -/
namespace RPC.Ordered
open Real
noncomputable section

def z : ℝ := 3/5
def beta (d : ℝ) : ℝ := (1-d)/2+431/1000*d
def adj (a ξ : ℝ) := (1-(a/(a+ξ))/2)⁻¹
def rate (t ξ : ℝ) := 3/(z*t)+1/(2*ξ)

variable {a l t ξ : ℝ}
lemma adj_pos (ha : 0 ≤ a) (hξ : 0 < ξ) : 0 < adj a ξ := by
  unfold adj
  have h : a/(a+ξ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact inv_pos.mpr (by linarith)

lemma pair (hl : 0 ≤ l) (ha : l ≤ a) (hξ : 0 < ξ) (ht : ξ ≤ t) :
    (a+z*t)^3 * adj a ξ ≤
      (l+t)^3 * 2 * exp (3*beta (ξ/t)/t*(a-l)) := by
  have ht' := hξ.trans_le ht
  have ha' := hl.trans ha
  have h := joint (div_nonneg (sub_nonneg.mpr ha) ht'.le)
    (div_nonneg hl ht'.le) (div_pos hξ ht') ((div_le_one ht').mpr ht)
  rw [← add_div,add_sub_cancel,show (a/t+3/5)/(l/t+1) = (a+z*t)/(l+t) by
    unfold z;field_simp,show (a/t+2*(ξ/t))/(a/t+ξ/t)=(a+2*ξ)/(a+ξ) by field_simp] at h
  have hb : 3*log ((a+z*t)/(l+t))-log ((a+2*ξ)/(a+ξ)) ≤ 3*beta (ξ/t)/t*(a-l) := by
    rw [show 3*beta (ξ/t)/t*(a-l) = 3*(beta (ξ/t)*((a-l)/t)) by ring]
    unfold beta
    linarith
  have he := exp_le_exp.mpr hb
  rw [exp_sub,show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_natCast_mul,
    exp_log (by unfold z;positivity),exp_log (by positivity)] at he
  have had : adj a ξ = 2/((a+2*ξ)/(a+ξ)) := by
    unfold adj
    rw [show 1-a/(a+ξ)/2 = (a+2*ξ)/(2*(a+ξ)) by field_simp;ring]
    field_simp
  rw [had,mul_assoc ((l+t)^3)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (l+t)^3))
  exact le_of_eq (by field_simp)

lemma small (ha : 0 ≤ a) (ht : 0 < t) (hξ : 0 < ξ) :
    (1+(z*t)⁻¹*a)^3 * adj a ξ ≤ exp (rate t ξ*a) := by
  have hh : adj a ξ ≤ exp (1/(2*ξ)*a) := by
    refine le_trans ?_ (add_one_le_exp _)
    unfold adj
    rw [show 1-a/(a+ξ)/2 = (a+2*ξ)/(2*(a+ξ)) by field_simp;ring]
    field_simp
    nlinarith
  have hp : 0 < z := by norm_num [z]
  have h := pow_le_pow_left₀ (show 0 ≤ (z*t)⁻¹*a + 1 by positivity) (add_one_le_exp _) 3
  rw [add_comm _ (1:ℝ),← exp_natCast_mul] at h
  refine (mul_le_mul h hh (adj_pos ha hξ).le (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  unfold rate
  push_cast
  ring

end
end RPC.Ordered
