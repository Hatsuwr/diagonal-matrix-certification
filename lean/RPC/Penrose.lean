module
public import RPC.Fit
@[expose] public section
namespace RPC.Application
open Matrix Real Proof Finset
open scoped ComplexOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def dagger (h : A.PosSemidef) : Matrix I I ℂ :=
  inBasis h.1.eigenvectorUnitary (fun i => (h.1.eigenvalues i)⁻¹)

lemma dagger_psd (h : A.PosSemidef) : (dagger h).PosSemidef :=
  inBasis_psd _ _ fun i => inv_nonneg.mpr (h.eigenvalues_nonneg i)

theorem penrose (h : A.PosSemidef) :
    A*dagger h*A=A ∧ dagger h*A*dagger h=dagger h ∧
    (A*dagger h).IsHermitian ∧ (dagger h*A).IsHermitian := by
  let U := h.1.eigenvectorUnitary
  let xs := h.1.eigenvalues
  have he : A= inBasis U xs := (inBasis_self h.1).symm
  have h1 : A*dagger h=inBasis U (fun i => xs i*(xs i)⁻¹) :=
    calc
      _ = inBasis U xs * dagger h := congrArg (· * dagger h) he
      _ = _ := (inBasis_mul ..).symm
  have h2 : dagger h*A=inBasis U (fun i => (xs i)⁻¹*xs i) :=
    calc
      _ = dagger h * inBasis U xs := congrArg (dagger h * ·) he
      _ = _ := (inBasis_mul ..).symm
  have hn (i) : 0 ≤ xs i := h.eigenvalues_nonneg i
  refine ⟨?_,?_,?_,?_⟩
  · rw [h1,he,← inBasis_mul]
    congr 1
    funext i
    by_cases hz : xs i=0
    · simp [hz]
    rw [mul_inv_cancel₀ hz,one_mul]
  · rw [h2]
    change _ * inBasis U (fun i => (xs i)⁻¹)=inBasis U (fun i => (xs i)⁻¹)
    rw [← inBasis_mul]
    congr 1
    funext i
    by_cases hz : xs i=0
    · simp [hz]
    rw [inv_mul_cancel₀ hz,one_mul]
  · rw [h1]
    exact (inBasis_psd _ _ (fun i => mul_nonneg (hn i) (inv_nonneg.mpr (hn i)))).1
  rw [h2]
  exact (inBasis_psd _ _ (fun i => mul_nonneg (inv_nonneg.mpr (hn i)) (hn i))).1

lemma square_root (h : A.PosSemidef) : ∃ B : Matrix I I ℂ, Bᴴ*B=A := by
  let U := h.1.eigenvectorUnitary
  let x := h.1.eigenvalues
  let f := fun i => Real.sqrt (x i)
  have hb := inBasis_psd U f (fun _ => Real.sqrt_nonneg _)
  refine ⟨inBasis U f,?_⟩
  have he : (fun i => f i*f i) = x := by
    funext i
    exact Real.mul_self_sqrt (h.eigenvalues_nonneg i)
  exact (show (inBasis U f)ᴴ * inBasis U f = A by
    rw [hb.1.eq,← inBasis_mul,he]
    exact inBasis_self h.1)

end
end RPC.Application
