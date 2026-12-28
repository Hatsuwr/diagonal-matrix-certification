module
public import RPC.Precondition
public import RPC.Examples
@[expose] public section
namespace RPC.Application
open Matrix Real Proof Finset
open scoped ComplexOrder
noncomputable section

variable {n : ℕ} {P H A R B : Matrix (Fin n) (Fin n) ℂ} {α w : ℝ}

lemma nonnegative {U : unitary (Matrix (Fin n) (Fin n) ℂ)} {x : Fin n → ℝ}
    (h : (inBasis U x).PosSemidef) (i : Fin n) : 0 ≤ x i := by
  rw [inBasis,Unitary.conjStarAlgAut_apply] at h
  have hU : IsUnit (U : Matrix (Fin n) (Fin n) ℂ) := Unitary.isUnit_coe
  exact Complex.zero_le_real.mp (posSemidef_diagonal_iff.mp
    (hU.posSemidef_star_right_conjugate_iff.mp h) i)

theorem inverse_root (hp : P.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℂ, B.PosSemidef ∧ Bᴴ*P*B=1 := by
  let U := hp.1.eigenvectorUnitary
  let x := hp.1.eigenvalues
  let f := fun i => (Real.sqrt (x i))⁻¹
  have hB := inBasis_psd U f (fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine ⟨_,hB,?_⟩
  have he : P=inBasis U x := (inBasis_self hp.1).symm
  rw [hB.1.eq,he,← inBasis_mul,← inBasis_mul]
  have ht (i) : f i*x i*f i=1 := by
    have hx : 0 < x i := hp.eigenvalues_pos i
    unfold f
    field_simp
    rw [Real.sq_sqrt hx.le]
  simp only [ht,inBasis_one]

def Certified (H P : Matrix (Fin n) (Fin n) ℂ) (α : ℝ) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) ℂ, B.PosSemidef ∧ Bᴴ*P*B=1 ∧
    ∃ h : (Bᴴ*H*B).IsHermitian, (∀ i, 1 ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ 1+α) ∧
      ∀ i j, h.eigenvalues i/h.eigenvalues j ≤ 1+α

lemma spectral_interval (h1 : (H-1).PosSemidef)
    (h2 : ((((1+α:ℝ):ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))-H).PosSemidef) :
    ∃ h : H.IsHermitian, (∀ i, 1 ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ 1+α) ∧
      ∀ i j, h.eigenvalues i/h.eigenvalues j ≤ 1+α := by
  have hh : H.IsHermitian := by
    simpa using h1.1.add (isHermitian_one (n:=Fin n) (α:=ℂ))
  have hlo (i) : 1 ≤ hh.eigenvalues i := by
    apply sub_nonneg.mp
    apply nonnegative (U:=hh.eigenvectorUnitary) (x:=fun j => hh.eigenvalues j-1) _ i
    rwa [inBasis_sub _ hh.eigenvalues (fun _ => 1),inBasis_one,inBasis_self]
  have hhi (i) : hh.eigenvalues i ≤ 1+α := by
    apply sub_nonneg.mp
    apply nonnegative (U:=hh.eigenvectorUnitary) (x:=fun j => 1+α-hh.eigenvalues j) _ i
    rwa [inBasis_sub _ (fun _ => 1+α) hh.eigenvalues,inBasis_const,inBasis_self]
  refine ⟨hh,fun i => ⟨hlo i,hhi i⟩,fun i j => ?_⟩
  exact (div_le_self (le_trans zero_le_one (hlo i)) (hlo j)).trans (hhi i)

theorem certificate (h : Sandwich A R w α) :
    Certified (regularized A w) (regularized (A-R) w) α := by
  obtain ⟨hp,hlo,hhi⟩ := h
  obtain ⟨B,hB,hp'⟩ := inverse_root hp
  refine ⟨B,hB,hp',?_⟩
  apply spectral_interval
  · have ht := hlo.conjTranspose_mul_mul_same B
    rwa [Matrix.mul_sub,Matrix.sub_mul,hp'] at ht
  have ht := hhi.conjTranspose_mul_mul_same B
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hp'] at ht
  rwa [Complex.ofReal_add,Complex.ofReal_one]

theorem stopping (hR : R.PosSemidef) (hAR : (A-R).PosSemidef) (hw : 0 < w)
    (h : (trace R).re ≤ w) : Certified (regularized A w) (regularized (A-R) w) 1 :=
  certificate (precondition hR hAR hw zero_le_one (by simpa using h))

end
end RPC.Application
