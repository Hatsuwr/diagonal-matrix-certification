module
public import RPC.Uniform
@[expose] public section
/-! The best-set lower bound forces C ≥ 2 even using only tolerance one. -/
namespace RPC.Selection
open Matrix Proof Finset Filter
open scoped ComplexOrder
noncomputable section
variable {r s t : ℕ} {C : ℝ}

/-- Sufficiency at tolerance one, including the dimension cap. -/
def Works (C : ℝ) : Prop :=
  ∀ {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef), 1 ≤ r → r ≤ n →
    expectedResidualTrace (min n ⌈C*(r:ℝ)⌉₊) A ≤ 2*tailEigenvalueSum A hA.1 r

theorem mean_upper (hc : Works C) (hr : 1 ≤ r) (ht : 0 < t) (hk : C*r ≤ (↑(r+s:ℕ):ℝ)) :
    W r s t ≤ 2 := by
  apply csSup_le ⟨0,zero_feasible _ _ _⟩
  rintro x ⟨A,hA,hh⟩
  have hrk : r+s < A.rank := by rw [full hA]; omega
  have hp := tailEigenvalueSum_pos hA.posSemidef (show r < A.rank by omega)
  apply le_of_mul_le_mul_right _ hp
  have hs := (hard_iff hA (Nat.le_add_right _ _)).mp hh
  have h := from_all_sets hA.posSemidef hrk _ (fun S heq _ => hs S heq)
  exact h.trans ((expectedResidualTrace_antitone hA.posSemidef
    ((min_le_right _ _).trans (Nat.ceil_le.mpr hk))).trans (hc A hA.posSemidef hr (by omega)))

lemma gap_numbers {M w : ℕ} (hm : 1 ≤ M) (hw : 2 ≤ w) :
    2 < (1-1/(16*((M:ℝ)+1))) * U ((M+1)*w) (M*w) ((16*(M+1))*(M*w)) := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hw' : (2:ℝ) ≤ w := by exact_mod_cast hw
  have hmp : 0 < M := hm
  have hwp : 0 < w := by omega
  unfold U
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α:=ℝ) M)]

theorem coefficient_lower (hbase : Excess.Core ratio) (hc : Works C) : 2 ≤ C := by
  by_contra! h
  obtain ⟨M,hM⟩ := exists_nat_gt (1/(2-C))
  have hp : 0 < 2-C := by linarith
  have hm : 0 < M := by exact_mod_cast (lt_trans (by positivity) hM : (0:ℝ) < M)
  have hg := uniform hbase (1/(16*((M:ℝ)+1))) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  let w := N+2
  let r := (M+1)*w
  let s := M*w
  let t := (16*(M+1))*(M*w)
  have hs : N ≤ s := by
    refine le_trans (show N ≤ w by unfold w; omega) (Nat.le_mul_of_pos_left _ hm)
  have hw : 2 ≤ w := by unfold w; omega
  have hw' : 0 < w := by omega
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := by unfold t; positivity
  have hk : C*r ≤ (↑(r+s:ℕ):ℝ) := by
    rw [div_lt_iff₀ hp] at hM
    unfold r s
    push_cast
    have ha : C*(M+1:ℝ) ≤ (M+1:ℝ)+M := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) w)]
  have hlo := (abs_lt.mp (hN s hs r t hr ht)).1
  have hh : 1-1/(16*((M:ℝ)+1)) < W r s t/U r s t := by linarith
  rw [lt_div_iff₀ (pos_U r s ht)] at hh
  exact (not_lt_of_ge (mean_upper hc hr ht hk)) ((gap_numbers hm hw).trans hh)

end
end RPC.Selection
