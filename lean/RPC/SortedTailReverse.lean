module

public import RPC.TraceNormBridge
public import RPC.SpectralSorted
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

open Matrix Finset
open scoped ComplexOrder BigOperators
noncomputable section
namespace Capture.TraceNormBridge

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "n" => Fintype.card I

omit [DecidableEq I] in
private theorem factor_cost_nonneg (U V : Matrix I I ℂ) :
    0 ≤ Capture.energyCost U V := by
  unfold Capture.energyCost
  exact div_nonneg (add_nonneg (Capture.nn U) (Capture.nn V)) (by norm_num)

private theorem factor_nuclear_nonneg (X : Matrix I I ℂ) :
    0 ≤ Capture.nuclear X := by
  unfold Capture.nuclear
  apply le_csInf
  · exact ⟨Capture.energyCost X 1,X,1,by simp,rfl⟩
  · rintro x ⟨U,V,_,rfl⟩
    exact factor_cost_nonneg U V

omit [DecidableEq I] in
private theorem factor_upper {X U V : Matrix I I ℂ}
    (h : X = U*Vᴴ) : Capture.nuclear X ≤ Capture.energyCost U V := by
  unfold Capture.nuclear
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro x ⟨U',V',_,rfl⟩
    exact factor_cost_nonneg U' V'
  · exact ⟨U,V,h,rfl⟩

theorem rankTail_le_sortedTail (k : ℕ) (A : Matrix I I ℂ) (hA : A.PosSemidef) :
    Capture.MarkedWitness.rankTail k A ≤ Capture.SpectralBridge.sortedTail k A := by
  classical
  let h := hA.isHermitian
  let E : Fin n ≃ I := Fintype.equivOfCardEq (Fintype.card_fin n)
  let m := min k n
  let inc : Fin m ↪ I := (Fin.castLEEmb (min_le_right k n)).trans E.toEmbedding
  let S := (Finset.univ : Finset (Fin m)).map inc
  let e := h.eigenvalues
  have e_apply (i : I) : e i = h.eigenvalues₀ (E.symm i) := by rfl
  have hcard : S.card = m := by simp [S]
  have hepos (i : I) : 0 ≤ e i := hA.eigenvalues_nonneg i
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  have huL : Uᴴ*U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have heig : A = U*diagR e*Uᴴ := by
    simpa [U,e,diagR,Unitary.conjStarAlgAut_apply,Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.spectral_theorem
  have htop : (∑ i ∈ S,e i) =
      ∑ j : Fin m,h.eigenvalues₀ (Fin.castLE (min_le_right k n) j) := by
    simp only [S,Finset.sum_map,e_apply]
    apply Finset.sum_congr rfl
    intro j _
    change h.eigenvalues₀ (E.symm (E (Fin.castLE (min_le_right k n) j))) = _
    rw [Equiv.symm_apply_apply]
  let c : I → ℝ := fun i => if i ∈ S then e i else 0
  let b : I → ℝ := fun i => if i ∈ S then 0 else e i
  let B := U*diagR c*Uᴴ
  have hcRank : (diagR c).rank ≤ S.card := by
    unfold diagR
    rw [Matrix.rank_diagonal]
    let f : {i : I // (c i : ℂ) ≠ 0} → ↥S :=
      fun i => ⟨i.val, by
        by_contra hn
        exact i.property (by simp [c,hn])⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply Subtype.ext
      exact congrArg (fun x : ↥S => x.1) hij
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hBrank : B.rank ≤ k := by
    have h1 : B.rank ≤ (U*diagR c).rank := Matrix.rank_mul_le_left _ _
    have h2 : (U*diagR c).rank ≤ (diagR c).rank := Matrix.rank_mul_le_right _ _
    exact h1.trans (h2.trans (hcRank.trans (by rw [hcard]; exact min_le_left _ _)))
  have hdiag : diagR e-diagR c = diagR b := by
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases hi : i ∈ S <;> simp [diagR,c,b,hi,Matrix.sub_apply]
    · simp [diagR,Matrix.sub_apply,Matrix.diagonal_apply_ne _ hij]
  have hRes : A-B = U*diagR b*Uᴴ := by
    rw [heig]
    unfold B
    rw [← Matrix.sub_mul,← Matrix.mul_sub,hdiag]
  have hbpos (i : I) : 0 ≤ b i := by
    unfold b
    split
    · exact le_rfl
    · exact hepos i
  let D := diagR fun i => Real.sqrt (b i)
  let R := U*D
  have hD : Dᴴ=D := diagR_star _
  have hDD : D*D=diagR b := diagR_sqrt_sq b hbpos
  have hfactor : A-B = R*Rᴴ := by
    rw [hRes]
    unfold R
    rw [Matrix.conjTranspose_mul,hD,← hDD]
    simp only [Matrix.mul_assoc]
  have hRR : Rᴴ*R = diagR b := by
    calc
      _ = D*(Uᴴ*U)*D := by
        unfold R
        simp only [Matrix.conjTranspose_mul,hD,Matrix.mul_assoc]
      _ = _ := by rw [huL,mul_one,hDD]
  have hcost : Capture.energyCost R R = ∑ i,b i := by
    unfold Capture.energyCost
    rw [hRR,diagR_trace]
    ring
  have hsum : A.trace.re = ∑ i,e i := by
    rw [heig,Matrix.trace_mul_comm (U*diagR e) Uᴴ,← Matrix.mul_assoc,huL,one_mul]
    exact diagR_trace _
  have hcsum : (∑ i,c i) = ∑ i ∈ S,e i := by
    unfold c
    rw [← Finset.sum_filter]
    simp
  have hsplit : (∑ i,e i) = (∑ i,c i)+(∑ i,b i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i∈S <;> simp [c,b,hi]
  have htail : Capture.SpectralBridge.sortedTail k A = ∑ i,b i := by
    rw [Capture.SpectralBridge.sortedTail,dite_eq_left h,
      Capture.SpectralBridge.sortedTailOf,← htop,hsum,hsplit,hcsum]
    ring
  calc
    _ ≤ Capture.nuclear (A-B) := by
      unfold Capture.MarkedWitness.rankTail
      apply csInf_le
      · refine ⟨0,?_⟩
        rintro x ⟨B',_,rfl⟩
        exact factor_nuclear_nonneg _
      · exact ⟨B,hBrank,rfl⟩
    _ ≤ Capture.energyCost R R := factor_upper hfactor
    _ = _ := hcost.trans htail.symm

theorem sortedTail_eq_rankTail (k : ℕ) (A : Matrix I I ℂ) (hA : A.PosSemidef) :
    Capture.SpectralBridge.sortedTail k A = Capture.MarkedWitness.rankTail k A :=
  le_antisymm (Capture.SpectralBridge.sortedTail_le_rankTail k A hA)
    (rankTail_le_sortedTail k A hA)

end Capture.TraceNormBridge

#print axioms Capture.TraceNormBridge.rankTail_le_sortedTail
#print axioms Capture.TraceNormBridge.sortedTail_eq_rankTail
