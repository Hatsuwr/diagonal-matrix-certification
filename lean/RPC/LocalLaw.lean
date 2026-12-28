module
public import RPC.Common
@[expose] public section
/-! A localized fourth likelihood bound. The multiplier depends only
on the original matrix and drops out when we sum Gaussian moments. -/
namespace RPC.Ordered
open Proof Proof.Gaussian Matrix MeasureTheory Real Finset
open scoped ComplexOrder
noncomputable section

def cap (r : ℕ) := ((4:ℝ)^4)^(r-1)*exp (price r)*exp (79/50*r)

lemma cancel {p w m d e a c f g h j b u : ℝ}
    (hw : 0 < w) (hm : 0 ≤ m) (hd : 0 < d) (he : 0 < e) (ha : 0 < a)
    (hc : 0 < c) (hf : 0 < f) (_hg : 0 < g) (hj : 0 ≤ j) (hb : 0 < b) (hu : 0 < u)
    (ho : p^4 ≤ c*m^3*j) (hwm : w*m ≤ 1)
    (hs : e^3*a ≤ (d*w)^3*b*f) (hi : b^2*(w*m)*j*u ≤ g*h) :
    p^4/(d/e)^3 * (b*(u*a)) ≤ c*f*g*h := by
  have hwm0 := mul_nonneg hw.le hm
  have hm' := mul_le_of_le_one_left hwm0 (pow_le_one₀ hwm0 hwm (n:=2))
  rw [← pow_succ] at hm'
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm'
    (by positivity : 0 ≤ b^2*j*u)) (by positivity : 0 ≤ c*f)
  calc
    _ = p^4*(e^3*a)*b*u/d^3 := by field_simp
    _ ≤ c*m^3*j*((d*w)^3*b*f)*b*u/d^3 := by gcongr
    _ = c*f*((w*m)^3*(b^2*j*u)) := by field_simp
    _ ≤ c*f*(w*m*(b^2*j*u)) := hh
    _ ≤ _ := by
      rw [show w*m*(b^2*j*u) = b^2*(w*m)*j*u by ring,mul_assoc (c*f) g]
      exact mul_le_mul_of_nonneg_left hi (by positivity)

variable {n r : ℕ} {A V : Matrix (Fin n) (Fin n) ℂ} {S : Finset (Fin n)}

set_option maxHeartbeats 700000 in
theorem one_set (hA : A.PosSemidef) (hr : 2 ≤ r) (hrk : r < A.rank)
    (hs : S.card = r) (hμ : 0 < pivotLaw A S)
    (hc : cutoff r*tailEigenvalueSum A hA.1 r ≤ (trace (setResidual A S)).re)
    (hv : V * Vᴴ = Tilt.ridge A (scale r (cutoff r*tailEigenvalueSum A hA.1 r)))
    (hi : Integrable (moment V S)) :
    pivotLaw A S ^ 4 / volumeLaw A hA.1 S ^ 3 *
      (2^r*(π^n*multiplier hA.1 (scale r (cutoff r*tailEigenvalueSum A hA.1 r)))) ≤
        cap r * ∫ w, moment V S w := by
  subst r
  let r := S.card
  let τ := tailEigenvalueSum A hA.1 r
  let E := setResidual A S
  let L := A-E
  let c := (trace E).re
  let t := scale r c
  let ξ := scale r (cutoff r*τ)
  have hτ : 0 < τ := tailEigenvalueSum_pos hA hrk
  have hξ : 0 < ξ := scaled _ (mul_pos (cut_pos hr) hτ)
  have ht : ξ ≤ t := div_le_div_of_nonneg_right hc (by positivity)
  have ht' := hξ.trans_le ht
  have hp := principal_posDef_of_pivotLaw_pos hA hrk hμ
  have hm := rootMean_posDef hA hrk hμ
  have hw := meanWeight_pd hp ht'
  have ht0 := Charge.root hA hp ht' (by
    change c/((↑S.card+1)/2)*(↑S.card+1) = 2*c
    field_simp)
  have h1 := det_mul_le_exp_trace hw.posSemidef hm.posSemidef
  rw [Fintype.card_coe] at h1
  have hwm := h1.trans (exp_le_one_iff.mpr (sub_nonpos.mpr ht0))
  have hL : L.PosSemidef := by
    unfold L E
    rw [terminal_part hA.1,extensionMatrix]
    exact hp.inv.posSemidef.mul_mul_conjTranspose_same _
  have hrl : L.rank ≤ r := by
    unfold L E
    rw [terminal_part hA.1]
    have hbound : (extensionMatrix A S).rank ≤ S.card := by simpa using rank_le_card_width (extensionMatrix A S)
    exact (rank_mul_le_left (extensionMatrix A S) (columns A S)ᴴ).trans hbound
  have hE : A-L = E := sub_sub_cancel _ _
  have hn : r ≤ n := hrk.le.trans (rank_le_width A)
  have h2 := full_spectrum hA hL (by rw [hE];exact setResidual_posSemidef hA hp) hn hrl hξ ht
  rw [hE,show L=A-setResidual A S from rfl,det_terminal_weight hA.1 hp ht'] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (local_cost hr hτ hc))
    (mul_nonneg (pow_nonneg (mul_nonneg (Complex.lt_def.mp hp.det_pos).1.le
      (Complex.lt_def.mp hw.det_pos).1.le) _) (by positivity)))
  have h4 := Tilt.local_bound hA hp hv hξ ht hi rfl hm ht0
  rw [show (4:ℝ)^S.card = (2^S.card)^2 by rw [← pow_mul,mul_comm S.card,pow_mul];norm_num] at h4
  have hprod : 0 ≤ ∏ i ∈ S, (rootMean A S i i).re :=
    prod_nonneg fun i hi => (Complex.lt_def.mp (hm.diag_pos (i:=⟨i,hi⟩))).1.le
  unfold volumeLaw cap
  exact cancel (Complex.lt_def.mp hw.det_pos).1 (Complex.lt_def.mp hm.det_pos).1.le
    (Complex.lt_def.mp hp.det_pos).1 (esymmEigenvalues_pos hA hrk.le)
    (multiplier_pos hA hξ) (by positivity) (exp_pos _) (exp_pos _)
    hprod (by positivity) (pow_pos pi_pos _) (fourth_occupation hA rfl hrk hμ) hwm h3 h4

theorem law (hA : A.PosSemidef) (hr : 2 ≤ r) (hrk : r < A.rank)
    (G : Finset (Finset (Fin n))) (hg : ∀ S ∈ G, S.card = r ∧ 0 < pivotLaw A S ∧
      cutoff r*tailEigenvalueSum A hA.1 r ≤ (trace (setResidual A S)).re) :
    ∑ S ∈ G, pivotLaw A S ^ 4 / volumeLaw A hA.1 S ^ 3 ≤ cap r := by
  have hξ := scaled r (mul_pos (cut_pos hr) (tailEigenvalueSum_pos hA hrk))
  obtain ⟨V,hv,hi,hu⟩ := common hA hξ G (fun S hs => (hg S hs).1)
  apply le_of_mul_le_mul_right _ (mul_pos (by positivity : 0 < (2:ℝ)^r)
    (mul_pos (pow_pos pi_pos n) (multiplier_pos hA hξ)))
  rw [Finset.sum_mul]
  have h := sum_le_sum (s:=G) (fun S hs => one_set hA hr hrk (hg S hs).1
    (hg S hs).2.1 (hg S hs).2.2 hv (hi S hs))
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left hu (by unfold cap;positivity))
end
end RPC.Ordered
