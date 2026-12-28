module
public import RPC.Worst
@[expose] public section
/-! From the finite lift to the sharp supremum inequality, for any excess. -/
namespace RPC.Selection
open Matrix Proof Finset Filter
open scoped ComplexOrder Topology
noncomputable section
variable {a b m r s t : ℕ} {L x : ℝ}

lemma ridge_limit {D : ℝ} (h : ∀ z : ℝ, 0 < z → L/(1+z*L) ≤ D) : L ≤ D := by
  have hlim : Tendsto (fun z : ℝ => L/(1+z*L)) (𝓝[>] 0) (𝓝 L) := by
    have hc : ContinuousAt (fun z : ℝ => L/(1+z*L)) 0 := by fun_prop (disch := norm_num)
    simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  exact le_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hz => h _ hz)

theorem amplify_one (hb : 0 < b) (_hr : a ≤ r) (ht : b ≤ t)
    (hfit : m*(a+s+b) ≤ r+s+b) (hx : x ∈ feasible a s b) : m*x ≤ W r s t := by
  have htp : 0 < t := by omega
  have hw := nonneg r s htp
  by_cases hm : m = 0
  · simpa [hm] using hw
  by_cases hx' : x ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx').trans hw
  have hxp := lt_of_not_ge hx'
  obtain ⟨B,hB,hBhard⟩ := hx
  let τ := tailEigenvalueSum B hB.1 a
  have hτ : 0 < τ := tailEigenvalueSum_pos hB.posSemidef (by rw [full hB]; omega)
  apply le_of_mul_le_mul_right _ hτ
  rw [mul_assoc]
  apply ridge_limit
  intro z hz
  have hall (S : Finset (Fin (a+s+b))) (hs : S.card + b = a+s+b) :
      x*τ ≤ (trace (setResidual B S)).re :=
    hBhard.on_set hB.posSemidef (hB.submatrix Subtype.val_injective) (by omega)
  obtain ⟨A,hA,hsmall,hsets⟩ := Lift.lift_pd (n:=r+s+b) (k:=r+s) (r:=r) (b:=a)
    (e:=r+s+b-m*(a+s+b)) hB hall (mul_nonneg hxp.le hτ.le) hz (Nat.pos_of_ne_zero hm)
    (by omega) (by omega) rfl
  have hs := (hard_iff hA (Nat.le_add_right _ _)).mpr hsets
  obtain ⟨C,hC,hch,hct⟩ := pad hA.posSemidef hs (show r+s+b ≤ r+s+t by omega) r
  exact (floor hC htp hch).trans (mul_le_mul_of_nonneg_left (hct.trans hsmall) hw)

/-- Increase target rank by replication in the precision matrix and increase
omissions independently by padding the covariance. -/
theorem amplify (hb : 0 < b) (hr : a ≤ r) (ht : b ≤ t)
    (hfit : m*(a+s+b) ≤ r+s+b) : (m:ℝ)*W a s b ≤ W r s t := by
  by_cases hm : m = 0
  · simpa [hm] using nonneg r s (hb.trans_le ht)
  have hmp : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  rw [mul_comm,← le_div_iff₀ hmp]
  refine csSup_le ⟨0,zero_feasible a s b⟩ ?_
  intro x hx
  rw [le_div_iff₀ hmp,mul_comm]
  exact amplify_one hb hr ht hfit hx

theorem lift_ratio (hb : 0 < b) (hr : a ≤ r) (ht : b ≤ t)
    (hfit : m*(a+s+b) ≤ r+s+b) :
    ratio a s b * ((b:ℝ)*(s+t)/((t:ℝ)*(s+b))) *
      ((m:ℝ)*(a+s+1)/(r+s+1)) ≤ ratio r s t := by
  have htp : 0 < t := by omega
  refine le_trans (b:=(m:ℝ)*W a s b/U r s t) ?_
    (div_le_div_of_nonneg_right (amplify hb hr ht hfit) (pos_U _ _ htp).le)
  refine le_of_eq ?_
  unfold ratio U
  field_simp

end
end RPC.Selection
