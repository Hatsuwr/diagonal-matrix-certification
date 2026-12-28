module
public import RPC.Lift
@[expose] public section
/-! A uniform finite ridge estimate for all omitted sets, including singular ones. -/
namespace RPC.Lift
open Proof Matrix
open scoped ComplexOrder
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t m e : ℕ} {z L : ℝ}

def ridge (A : Matrix ι ι ℂ) (z : ℝ) := A + (z:ℂ) • (1 : Matrix ι ι ℂ)

lemma ridge_trace {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hz : 0 < z) :
    (trace (ridge A z)⁻¹).re = ∑ i, (hA.1.eigenvalues i+z)⁻¹ := by
  let U := hA.1.eigenvectorUnitary
  let v := hA.1.eigenvalues
  have h : ridge A z = inBasis U (fun i => v i + z) := by
    rw [inBasis_add,inBasis_const,show inBasis U v = A from inBasis_self hA.1]
    rfl
  rw [h,inBasis_inv _ _ (fun i => (add_pos_of_nonneg_of_pos (hA.eigenvalues_nonneg i) hz).ne'),
    trace_inBasis]

theorem ridge_bound {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hz : 0 < z)
    (hL : 0 ≤ L) (h : A.det ≠ 0 → L ≤ (trace A⁻¹).re) :
    L/(1+z*L) ≤ (trace (ridge A z)⁻¹).re := by
  let U := hA.1.eigenvectorUnitary
  let v := hA.1.eigenvalues
  have hv (i) : 0 ≤ v i := hA.eigenvalues_nonneg i
  rw [ridge_trace hA hz]
  change _ ≤ ∑ i, (v i+z)⁻¹
  by_cases hzero : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := hzero
    refine le_trans ?_ (Finset.single_le_sum (f:=fun j => (v j+z)⁻¹)
      (fun j _ => inv_nonneg.mpr (add_nonneg (hv j) hz.le)) (Finset.mem_univ i))
    rw [hi,zero_add,← one_div,div_le_div_iff₀ (by positivity) hz]
    nlinarith
  push Not at hzero
  have h1 : inBasis U v = A := inBasis_self hA.1
  have ha : A.det ≠ 0 := by
    rw [← h1,det_inBasis]
    exact Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hzero i)
  let C := ∑ i, (v i)⁻¹
  have hc : L ≤ C := by
    have ht := h ha
    rw [← h1,inBasis_inv _ _ hzero,trace_inBasis] at ht
    exact ht
  have hp : 0 ≤ C := hL.trans hc
  have hp' : 0 < 1+z*C := by positivity
  calc
    _ ≤ C/(1+z*C) := by
      rw [div_le_div_iff₀ (by positivity) hp']
      linarith
    _ = ∑ i, (v i)⁻¹/(1+z*C) := by rw [← Finset.sum_div]
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hu : 0 < v i := (hv i).lt_of_ne (Ne.symm (hzero i))
      have hi : (v i)⁻¹ ≤ C := Finset.single_le_sum (f:=fun j => (v j)⁻¹)
        (fun j _ => inv_nonneg.mpr (hv j)) (Finset.mem_univ i)
      have hi' : 1 ≤ C*v i := by rw [← one_div,div_le_iff₀ hu] at hi; exact hi
      rw [← one_div,← one_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hi' hz.le]

omit [Fintype ι] in
lemma ridge_minor (A : Matrix ι ι ℂ) (z : ℝ) {f : Fin t → ι} (hf : Function.Injective f) :
    (ridge A z).submatrix f f = ridge (A.submatrix f f) z := by
  ext i j
  simp [ridge,Matrix.one_apply,hf.eq_iff]

/-- Finite precision certificate. It needs no uniform conditioning of the good
subsets. Every bad restriction is covered by the singular case of ridge_bound. -/
theorem all_omissions {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (h : Strong A t L)
    (hL : 0 ≤ L) (hm : 0 < m) (hz : 0 < z)
    {f : Fin t → Labels ι m e} (hf : Function.Injective f) :
    (m*L)/(1+z*(m*L)) ≤ (trace ((ridge (embed m e A) z).submatrix f f)⁻¹).re := by
  rw [ridge_minor _ _ hf]
  exact ridge_bound ((embed_psd hA _ _).submatrix f) hz
    (mul_nonneg (Nat.cast_nonneg _) hL) (amplify h hm e f)

end
end RPC.Lift
