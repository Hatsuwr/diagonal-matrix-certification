module
public import RPC.WeightDet
@[expose] public section
/-! Ordered eigenvalue comparison from spectral truncation. An excess
above a threshold needs one dimension per positive direction. -/
namespace RPC.Ordered
open Proof Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {n r : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}

def slots (n : ℕ) := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))

lemma card_head (hr : r ≤ n) : (headIndices n r).card = r := by
  let e := slots n
  let f : Fin r → Fin (Fintype.card (Fin n)) :=
    fun i => ⟨i.val,lt_of_lt_of_le i.isLt (by simpa using hr)⟩
  have hf (i) : e (f i) ∈ headIndices n r := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (e.symm (e (f i))).val < r
    rw [Equiv.symm_apply_apply]
    exact i.isLt
  have hin : Function.Injective (fun i => (⟨_,hf i⟩ : ↥(headIndices n r))) := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val (Fintype.card (Fin n))) (e.injective (congrArg Subtype.val h)))
  exact le_antisymm (card_headIndices_le _ _) (by simpa using Fintype.card_le_of_injective _ hin)

lemma rank_upper {c : ℝ} (hA : A.IsHermitian) (hc : ∀ i ∈ (headIndices n r)ᶜ, hA.eigenvalues i ≤ c) :
    ∃ Y : Matrix (Fin n) (Fin n) ℂ, Y.rank ≤ r ∧ (Y+((c:ℂ) • 1)-A).PosSemidef := by
  classical
  let a := hA.eigenvalues
  let y := fun i => max 0 (a i-c)
  let U := hA.eigenvectorUnitary
  refine ⟨inBasis U y,?_,?_⟩
  · unfold inBasis
    rw [Unitary.conjStarAlgAut_apply]
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
    rw [rank_diagonal]
    let T := {i // (y i:ℂ) ≠ 0}
    have hm (i : T) : i.val ∈ headIndices n r := by
      by_contra h
      have hh : a i.val ≤ c := hc _ (mem_compl.mpr h)
      exact i.property (by simp [y,max_eq_left (sub_nonpos.mpr hh)])
    have hi : Function.Injective (fun i : T => (⟨_,hm i⟩ : ↥(headIndices n r))) :=
      fun _ _ h => Subtype.ext (congrArg (fun t : ↥(headIndices n r) => t.val) h)
    exact (Fintype.card_le_of_injective _ hi).trans (by simp [card_headIndices_le])
  have hh := inBasis_psd U (fun i => y i+c-a i) (fun i => by
    linarith [show a i-c ≤ y i from le_max_right _ _])
  rw [inBasis_sub _ (fun i => y i+c) a, inBasis_add _ y (fun _ => c),inBasis_const,
    show inBasis U a = A from inBasis_self hA] at hh
  exact hh

lemma rank_lower {c : ℝ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.IsHermitian) (hc : ∀ i ∈ headIndices n r, c < hL.eigenvalues i)
    (h : (Y+((c:ℂ) • 1)-L).PosSemidef) : (headIndices n r).card ≤ Y.rank := by
  let U := hL.eigenvectorUnitary
  let f : ↥(headIndices n r) → Fin n := (↑)
  let φ := Unitary.conjStarAlgAut ℂ _ (star U)
  have hp : (φ (Y+((c:ℂ) • 1)-L)).PosSemidef := by
    unfold φ
    rw [Unitary.conjStarAlgAut_star_apply,star_eq_conjTranspose]
    exact h.conjTranspose_mul_mul_same _
  have he : φ L = diagonal (fun i => (hL.eigenvalues i:ℂ)) :=
    hL.conjStarAlgAut_star_eigenvectorUnitary
  rw [map_sub,map_add,map_smul,map_one,he] at hp
  let D := diagonal fun i => (hL.eigenvalues i:ℂ)
  have hpd : ((D-(c:ℂ) • 1).submatrix f f).PosDef := by
    change (D.submatrix f f - (c:ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix f f)).PosDef
    unfold D
    rw [submatrix_diagonal _ f Subtype.val_injective,
      submatrix_one f Subtype.val_injective,← diagonal_one,← diagonal_smul,diagonal_sub]
    exact posDef_diagonal_iff.mpr fun i => sub_pos.mpr (by
      simp [f,Complex.lt_def,hc i.val i.property])
  have hy : ((φ Y).submatrix f f).PosDef := by
    have hh := PosDef.posSemidef_add (hp.submatrix f) hpd
    change ((φ Y+(c:ℂ) • 1-D+(D-(c:ℂ) • 1)).submatrix f f).PosDef at hh
    rw [show φ Y+(c:ℂ) • 1-D+(D-(c:ℂ) • 1) = φ Y by abel] at hh
    exact hh
  have hb := rank_submatrix_le (φ Y) f f
  rw [rank_of_isUnit _ hy.isUnit,Fintype.card_coe] at hb
  refine hb.trans ?_
  unfold φ
  rw [Unitary.conjStarAlgAut_star_apply]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem eigen_le (hA : A.IsHermitian) (hL : L.IsHermitian) (hle : (A-L).PosSemidef)
    (j : Fin n) : hL.eigenvalues j ≤ hA.eigenvalues j := by
  by_contra! h
  let e := slots n
  let k := (e.symm j).val
  have hk : k < n := by simpa [k] using (e.symm j).isLt
  obtain ⟨Y,hy,hh⟩ := rank_upper (r:=k) (c:=hA.eigenvalues j) hA (by
    intro i hi
    have he : k ≤ (e.symm i).val :=
      le_of_not_gt fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact hA.eigenvalues₀_antitone (show e.symm j ≤ e.symm i from he))
  have ht := hh.add hle
  rw [sub_add_sub_cancel] at ht
  have hb := rank_lower (r:=k+1) hL (by
    intro i hi
    have he : (e.symm i).val < k+1 := (mem_filter.mp hi).2
    exact h.trans_le (hL.eigenvalues₀_antitone (show e.symm i ≤ e.symm j from Nat.le_of_lt_succ he))) ht
  rw [card_head hk] at hb
  omega


theorem after_rank (hL : L.PosSemidef) (hr : L.rank ≤ r) :
    ∀ i ∈ (headIndices n r)ᶜ, hL.1.eigenvalues i = 0 := by
  intro i hi
  by_contra hn
  have hp := lt_of_le_of_ne (hL.eigenvalues_nonneg i) (Ne.symm hn)
  let e := slots n
  have he : r ≤ (e.symm i).val :=
    le_of_not_gt fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hb := rank_lower (r:=r+1) (c:=0) (Y:=L) hL.1 (by
      intro j hj
      have hlt : (e.symm j).val < r+1 := (mem_filter.mp hj).2
      have hle : (e.symm j).val ≤ (e.symm i).val := (Nat.le_of_lt_succ hlt).trans he
      exact hp.trans_le (hL.1.eigenvalues₀_antitone (show e.symm j ≤ e.symm i from hle)))
      (by simp [PosSemidef.zero])
  have hm : r < n := by simpa using (he.trans_lt (e.symm i).isLt)
  rw [card_head hm] at hb
  omega

theorem gap (hA : A.IsHermitian) (hL : L.PosSemidef) (hr : L.rank ≤ r) :
    ∑ i ∈ headIndices n r, (hA.eigenvalues i - hL.1.eigenvalues i) =
      (trace (A-L)).re - tailEigenvalueSum A hA r := by
  have h0 : tailEigenvalueSum L hL.1 r = 0 := by
    rw [tail_eq_sum_compl]
    exact sum_eq_zero (after_rank hL hr)
  rw [sum_sub_distrib, trace_sub, Complex.sub_re]
  linarith only [h0, head_sum_add_tail hA r,head_sum_add_tail hL.1 r]

end
end RPC.Ordered
