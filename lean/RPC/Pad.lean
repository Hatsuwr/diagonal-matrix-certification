module
public import RPC.Fit
@[expose] public section
/-! Adjoining unused labels. Compression of a fit supported on k rows
is still supported on at most k rows, including for singular fits. -/
namespace RPC.Selection
open Matrix Proof Finset
open scoped ComplexOrder
noncomputable section
variable {n N k r : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {L : ℝ}

lemma split_head (hA : A.PosSemidef) (r : ℕ) :
    ∃ E, E.PosSemidef ∧ (A-E).PosSemidef ∧ (A-E).rank ≤ r ∧
      (trace E).re = tailEigenvalueSum A hA.1 r := by
  let U := hA.1.eigenvectorUnitary
  let H := headIndices n r
  let d := hA.1.eigenvalues
  let w : Fin n → ℝ := fun i => if i ∈ H then 0 else d i
  have hd (i) : 0 ≤ d i := hA.eigenvalues_nonneg _
  have hw (i) : 0 ≤ w i := by unfold w; split <;> simp [hd]
  have he (i) : 0 ≤ d i-w i := by unfold w; split <;> simp [hd]
  refine ⟨inBasis U w,inBasis_psd U w hw,?_,?_,?_⟩
  · have hh := inBasis_psd U _ he
    rw [inBasis_sub,show inBasis U d = A from inBasis_self hA.1] at hh
    exact hh
  · rw [show A-inBasis U w = inBasis U (fun i => d i-w i) by
          rw [inBasis_sub,show inBasis U d = A from inBasis_self hA.1],
        inBasis,Unitary.conjStarAlgAut_apply]
    apply (Matrix.rank_mul_le_left _ _).trans
    apply (Matrix.rank_mul_le_right _ _).trans
    apply le_trans _ (card_headIndices_le n r)
    apply rank_le_card_of_support_subset _ H
    rw [Function.support_subset_iff']
    intro i hi
    change i ∉ H at hi
    ext j
    simp [Matrix.row,diagonal_apply,w,hi]
  rw [trace_inBasis,tail_eq_sum_compl,← Finset.sum_add_sum_compl H]
  rw [Finset.sum_eq_zero (s:=H) (f:=w) (fun i hi => by simp [w,hi]),zero_add]
  exact sum_congr rfl fun i hi => ite_eq_right (mem_compl.mp hi)

lemma enlarge_tail (hA : A.PosSemidef) (r : ℕ) {z : ℝ} (hz : 0 < z) :
    ∃ (C : Matrix (Fin n) (Fin n) ℂ) (hC : C.PosDef),
      (C-A).PosSemidef ∧
      tailEigenvalueSum C hC.1 r ≤ tailEigenvalueSum A hA.1 r + z*n := by
  let D := (z:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hd : D.PosDef := PosDef.one.smul (Complex.zero_lt_real.mpr hz)
  have hC := PosDef.posSemidef_add hA hd
  refine ⟨A+D,hC,by rw [add_sub_cancel_left]; exact hd.posSemidef,?_⟩
  obtain ⟨E,hE,hF,hR,he⟩ := split_head hA r
  have hf : A+D-(E+D)=A-E := by abel
  refine (tail_le_remainder hC.posSemidef (hE.add hd.posSemidef) (by rw [hf]; exact hF)
    (by rw [hf]; exact hR)).trans_eq ?_
  rw [trace_add,Complex.add_re,he]
  simp [D,trace_smul,trace_one]

theorem pad (hA : A.PosSemidef) (hh : Hard A k L) (hn : n ≤ N) (r : ℕ) :
    ∃ (C : Matrix (Fin N) (Fin N) ℂ) (hC : C.PosSemidef),
      Hard C k L ∧ tailEigenvalueSum C hC.1 r ≤ tailEigenvalueSum A hA.1 r := by
  classical
  let f : Fin n → Fin N := Fin.castLE hn
  have hf : Function.Injective f := Fin.castLE_injective hn
  let P := (1 : Matrix (Fin N) (Fin N) ℂ).submatrix id f
  have pack (B : Matrix (Fin N) (Fin N) ℂ) : Pᴴ * B * P = B.submatrix f f := by
    have hp : Pᴴ = (1 : Matrix (Fin N) (Fin N) ℂ).submatrix f id := by
      unfold P; rw [conjTranspose_submatrix,conjTranspose_one]
    rw [hp]
    have hr : (1 : Matrix (Fin N) (Fin N) ℂ).submatrix f id * B = B.submatrix f id :=
      one_submatrix_mul f (Equiv.refl _) B
    rw [hr]
    exact mul_submatrix_one (Equiv.refl _) f (B.submatrix f id)
  have hi : Pᴴ*P=1 := by
    have he := pack 1
    rw [Matrix.mul_one] at he
    rw [he]
    ext i j
    simp [Matrix.one_apply,hf.eq_iff]
  let C := P*A*Pᴴ
  have hC : C.PosSemidef := hA.mul_mul_conjTranspose_same _
  refine ⟨C,hC,?_,?_⟩
  · intro S hs B hb
    let T := S.preimage f hf.injOn
    have ht : T.card ≤ k := by
      unfold T
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hs
    have hs' : Supported T (B.submatrix f f) := by
      intro i hi j
      exact hb (f i) (fun h => hi (Finset.mem_preimage.mpr h)) (f j)
    refine (hh T ht _ hs').trans ?_
    let M := (1-B)ᴴ*C*(1-B)
    have hM : M.PosSemidef := hC.conjTranspose_mul_mul_same _
    have he : Pᴴ*(1-B)*P = 1 - B.submatrix f f := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hi,pack]
    have hid : (1-B.submatrix f f)ᴴ*A*(1-B.submatrix f f) = Pᴴ*M*P := by
      rw [← he,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
      unfold M C
      simp only [Matrix.mul_assoc]
    rw [cost,hid,pack]
    change (trace (M.submatrix f f)).re ≤ (trace M).re
    rw [re_trace_eq_sum_diag,re_trace_eq_sum_diag]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => (M i i).re)
      (Finset.subset_univ (Finset.univ.image f)) (fun i _ _ => re_diag_nonneg hM i)
    rw [Finset.sum_image hf.injOn] at hle
    exact hle
  obtain ⟨E,hE,hF,hR,he⟩ := split_head hA r
  have hx : C-P*E*Pᴴ=P*(A-E)*Pᴴ := by rw [Matrix.mul_sub,Matrix.sub_mul]
  refine (tail_le_remainder hC (hE.mul_mul_conjTranspose_same P)
    (by rw [hx]; exact hF.mul_mul_conjTranspose_same _) ?_).trans_eq ?_
  · rw [hx]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hR)
  rw [trace_mul_comm,← Matrix.mul_assoc,hi,Matrix.one_mul,he]
end
end RPC.Selection
