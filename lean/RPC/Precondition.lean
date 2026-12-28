module
public import RPC.Budgets
@[expose] public section
/-! A trace check on the actual residual certifies two matrix inequalities for a ridge preconditioner. -/
namespace RPC
open Proof Matrix Real
open scoped ComplexOrder
noncomputable section
variable {n r j m : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ}
variable {α w ε M ρ δ q : ℝ}

def regularized (A : Matrix (Fin n) (Fin n) ℂ) (w : ℝ) := A + (w:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

def Sandwich (A R : Matrix (Fin n) (Fin n) ℂ) (w α : ℝ) : Prop :=
  let P := regularized (A-R) w
  let H := regularized A w
  P.PosDef ∧ (H-P).PosSemidef ∧ (((1:ℂ)+α) • P - H).PosSemidef

theorem precondition (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hw : 0 < w) (ha : 0 ≤ α) (h : (trace R).re ≤ α*w) : Sandwich A R w α := by
  have hu : ((↑(α*w):ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - R).PosSemidef := by
    have hi : ∀ i, 0 ≤ α*w - hR.1.eigenvalues i := by
      intro i
      apply sub_nonneg.mpr
      refine le_trans ?_ h
      rw [trace_re_eq_sum_eigenvalues hR.1]
      exact Finset.single_le_sum (f:=hR.1.eigenvalues) (fun j _ => hR.eigenvalues_nonneg j)
        (Finset.mem_univ i)
    have hh := inBasis_psd hR.1.eigenvectorUnitary _ hi
    rw [inBasis_sub _ (fun _ => α*w) hR.1.eigenvalues, inBasis_const,inBasis_self hR.1] at hh
    exact hh
  unfold Sandwich regularized
  refine ⟨PosDef.posSemidef_add hAR (PosDef.one.smul (Complex.zero_lt_real.mpr hw)),?_,?_⟩
  · simpa using hR
  have hi := (hAR.smul (Complex.zero_le_real.mpr ha)).add hu
  rw [Complex.ofReal_mul,mul_smul] at hi
  simp only [add_smul,one_smul,smul_add,smul_sub] at hi ⊢
  convert hi using 1
  abel

open Classical in
def violation (A : Matrix (Fin n) (Fin n) ℂ) (w α : ℝ) (R : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  if Sandwich A R w α then 0 else 1

theorem precondition_run (hA : A.PosSemidef) (hr : 1 ≤ r) (hq : 0 < q) (he : q < ε)
    (hM : 0 < M) (hp : 0 < ρ) (hd : ρ < δ)
    (hc : costOK r j M ρ) (hm : speed r q M-speed r q ε-log (δ-ρ) ≤ m*log (1+q))
    (hw : 0 < w) (ha : 0 ≤ α) (ht : (1+ε)*tailEigenvalueSum A hA.1 r ≤ α*w) :
    expectation (violation A w α) (min n (r+j+m)) A ≤ δ := by
  refine le_trans ?_ (sharp_run hA hr hq he hM hp hd hc hm)
  refine expectation_mono hA (fun X hX hAX => ?_) _
  unfold violation failure
  split
  · split <;> norm_num
  next h =>
    have htr : (1+ε)*tailEigenvalueSum A hA.1 r < (trace X).re :=
      lt_of_not_ge fun hh => h (precondition hX hAX hw ha (hh.trans ht))
    rw [ite_eq_left htr]

end
end RPC
