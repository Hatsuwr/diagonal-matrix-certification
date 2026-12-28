module
public import RPC.Products
public import Mathlib.Algebra.Order.Chebyshev
@[expose] public section
/-! Upper estimate with the finite-dimension factor. -/
namespace RPC
open Proof Matrix Finset
open scoped ComplexOrder
noncomputable section
variable {n : ℕ} {x : Fin n → ℝ}

def elem (x : Fin n → ℝ) (k : ℕ) (S : Finset (Fin n)) : ℝ :=
  ∑ T ∈ S.powersetCard k, ∏ i ∈ T, x i

lemma elem_insert {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (k : ℕ) :
    elem x (k+1) (insert i S) = elem x (k+1) S + x i * elem x k S := by
  unfold elem
  rw [powersetCard_succ_insert hi, sum_union, sum_image, Finset.mul_sum]
  · refine congrArg _ (Finset.sum_congr rfl fun T hT => ?_)
    exact prod_insert (fun he => hi ((mem_powersetCard.mp hT).1 he))
  · intro T hT U hU he
    have h := congrArg (fun V : Finset (Fin n) => V.erase i) he
    have h1 : i ∉ T := fun he' => hi ((mem_powersetCard.mp hT).1 he')
    have h2 : i ∉ U := fun he' => hi ((mem_powersetCard.mp hU).1 he')
    simpa [h1,h2] using h
  · refine disjoint_left.mpr (fun T hT h => ?_)
    obtain ⟨U,_,rfl⟩ := mem_image.mp h
    exact hi ((mem_powersetCard.mp hT).1 (mem_insert_self i U))

lemma elem_anti (hx : ∀ i, 0 ≤ x i) (k : ℕ) {i j : Fin n} (h : x i < x j) :
    elem x k (univ.erase j) ≤ elem x k (univ.erase i) := by
  cases k with
  | zero => simp [elem]
  | succ k =>
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    let V := ((univ : Finset (Fin n)).erase i).erase j
    have h1 : insert i V = univ.erase j := by
      unfold V
      rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hij,mem_univ _⟩)]
    have h2 : insert j V = univ.erase i := insert_erase (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
    rw [← h1, ← h2, elem_insert (show i ∉ V by simp [V]),elem_insert (show j ∉ V by simp [V])]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.le
      (sum_nonneg fun T _ => prod_nonneg fun l _ => hx l))

lemma omit_label (x : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    elem x k (univ.erase i) =
      ∑ T ∈ (univ.powersetCard k).filter (i ∉ ·), ∏ j ∈ T, x j := by
  unfold elem
  congr 1
  ext T
  simp [Finset.subset_erase,and_comm]

lemma extend (x : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    elem x k (univ.erase i) * x i =
      ∑ T ∈ (univ.powersetCard (k+1)).filter (i ∈ ·), ∏ j ∈ T, x j := by
  rw [omit_label,Finset.sum_mul]
  symm
  refine Finset.sum_bij' (fun S _ => S.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hs,hi⟩ := mem_filter.mp hS
    simp [card_erase_of_mem hi,(mem_powersetCard.mp hs).2]
  · intro T hT
    obtain ⟨ht,hi⟩ := mem_filter.mp hT
    simp [card_insert_of_notMem hi,(mem_powersetCard.mp ht).2]
  · exact fun S hS => insert_erase (mem_filter.mp hS).2
  · exact fun T hT => erase_insert (mem_filter.mp hT).2
  exact fun S hS => (prod_erase_mul _ _ (mem_filter.mp hS).2).symm

theorem finite_tail (hx : ∀ i, 0 ≤ x i) (T : Finset (Fin n)) (k : ℕ) :
    (T.card:ℝ) * ((k+1+T.card-(n:ℝ)) * elem x (k+1) univ) ≤
      ((n:ℝ)-k)*elem x k univ * ∑ i ∈ T, x i := by
  let f := fun i => elem x k (univ.erase i)
  have ha : AntivaryOn f x (T : Set (Fin n)) := fun _ _ _ _ hij => elem_anti hx k hij
  have hu : ∑ i ∈ T, f i ≤ ((n:ℝ)-k)*elem x k univ := by
    simp only [f,omit_label]
    calc
      _ = ∑ S ∈ univ.powersetCard k, ∑ _i ∈ T \ S, ∏ j ∈ S, x j :=
        Finset.sum_comm' (f:=fun _ S => ∏ j ∈ S, x j) (fun i S => by simp [and_comm,and_left_comm])
      _ ≤ _ := by
        rw [elem,Finset.mul_sum]
        refine Finset.sum_le_sum (fun S hS => ?_)
        rw [Finset.sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hx i)
        have hsub : T \ S ⊆ Sᶜ := fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
        have hc := card_le_card hsub
        rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hS).2] at hc
        have hk : k ≤ n := by simpa [(mem_powersetCard.mp hS).2] using card_le_univ S
        rw [← Nat.cast_sub hk]
        exact_mod_cast hc
  have hl : (k+1+T.card-(n:ℝ)) * elem x (k+1) univ ≤ ∑ i ∈ T, f i * x i := by
    simp only [f,extend]
    calc
      _ ≤ ∑ S ∈ univ.powersetCard (k+1), ∑ _i ∈ T ∩ S, ∏ j ∈ S, x j := by
        rw [elem,Finset.mul_sum]
        refine Finset.sum_le_sum (fun S hS => ?_)
        rw [Finset.sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hx i)
        have he := card_inter_add_card_union T S
        have hh := card_le_univ (T ∪ S)
        rw [Fintype.card_fin] at hh
        rw [(mem_powersetCard.mp hS).2] at he
        rw [sub_le_iff_le_add]
        exact_mod_cast (show k+1+T.card ≤ (T ∩ S).card+n by omega)
      _ = _ := (Finset.sum_comm' (f:=fun _ S => ∏ j ∈ S, x j)
        (fun i S => by simp [and_comm,and_assoc])).symm
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
    (ha.card_mul_sum_le_sum_mul_sum.trans (mul_le_mul_of_nonneg_right hu
      (sum_nonneg fun i _ => hx i)))

end
end RPC
