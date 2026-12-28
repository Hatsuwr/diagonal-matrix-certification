module
public import RPC.RatioJoint
@[expose] public section
namespace RPC.Ordered
open Real
noncomputable section

def cutoff (r : ℕ) : ℝ := 13*(r:ℝ)/(r+8)
def scale (r : ℕ) (c : ℝ) := c/(((r:ℝ)+1)/2)
def price (r : ℕ) := 809/1000*(r:ℝ)+276/100

variable {r : ℕ} {c τ : ℝ}
lemma cut_pos (hr : 2 ≤ r) : 0 < cutoff r := by
  have hp : 0 < r := by omega
  unfold cutoff
  positivity
lemma scaled (r : ℕ) (hc : 0 < c) : 0 < scale r c := by unfold scale;positivity

theorem local_cost (hr : 2 ≤ r) (hτ : 0 < τ) (hc : cutoff r*τ ≤ c) :
    3*beta (scale r (cutoff r*τ)/scale r c)/scale r c*(c-τ) +
      rate (scale r c) (scale r (cutoff r*τ))*τ ≤ price r := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hb := cut_pos hr
  have hb' : cutoff r ≤ 13 := by
    unfold cutoff
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp := (mul_pos hb hτ).trans_le hc
  let b := cutoff r
  let d := b*τ/c
  let q := ((r:ℝ)+1)/2
  have hq : 0 < q := by unfold q; positivity
  have hd : 0 < d := div_pos (mul_pos hb hτ) hp
  have hd' : d ≤ 1 := (div_le_one hp).mpr hc
  have he : scale r (cutoff r*τ)/scale r c = d := by
    change (b*τ/q)/(c/q) = b*τ/c
    field_simp
  rw [he]
  have hb0 : 0 < b := hb
  have hpoly : 3*beta d*(1-d/b)+5*d/b+1/(2*b) ≤ 1293/1000+4207/(1000*b) := by
    unfold beta
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hb'),
      mul_nonneg hd.le (sub_nonneg.mpr hd')]
  calc
    _ = (3*beta d*(1-d/b)+5*d/b+1/(2*b))*q := by
      unfold rate z
      change 3*beta d/(c/q)*(c-τ)+(3/(3/5*(c/q))+1/(2*(b*τ/q)))*τ = _
      unfold d
      field_simp
      ring
    _ ≤ (1293/1000+4207/(1000*b))*q := mul_le_mul_of_nonneg_right hpoly hq.le
    _ ≤ price r := by
      have hr0 : 0 < (r:ℝ) := by linarith
      unfold price q b cutoff
      field_simp
      nlinarith
end
end RPC.Ordered
