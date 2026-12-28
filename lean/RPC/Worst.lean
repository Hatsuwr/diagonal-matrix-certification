module
public import RPC.Pad
public import RPC.AllExcess
@[expose] public section
/-! Sharpness as a supremum over genuine matrices. Regularization by a
vanishing scalar multiple of the identity preserves lower witnesses. -/
namespace RPC.Selection
open Matrix Proof Finset Filter
open scoped ComplexOrder Topology
noncomputable section
variable {r s t n k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {L x : ℝ}

def U (r s t : ℕ) : ℝ := t*((r:ℝ)+s+1)/(((s:ℝ)+t)*(s+1))

def feasible (r s t : ℕ) : Set ℝ :=
  {x | ∃ (A : Matrix (Fin (r+s+t)) (Fin (r+s+t)) ℂ) (hA : A.PosDef),
        Hard A (r+s) (x * tailEigenvalueSum A hA.1 r)}

def W (r s t : ℕ) := sSup (feasible r s t)

def ratio (r s t : ℕ) := W r s t / U r s t

lemma pos_U (r s : ℕ) (ht : 0 < t) : 0 < U r s t := by unfold U; positivity

lemma zero_feasible (r s t : ℕ) : 0 ∈ feasible r s t := by
  refine ⟨1,PosDef.one,?_⟩
  rw [zero_mul]
  exact fun S _ B _ => cost_nonneg PosDef.one.posSemidef B

lemma full (hA : A.PosDef) : A.rank = n := by rw [rank_of_isUnit _ hA.isUnit,Fintype.card_fin]

lemma pd_upper (ht : 0 < t) (hx : x ∈ feasible r s t) : x ≤ U r s t := by
  obtain ⟨A,hA,hh⟩ := hx
  have hrk : r+s < A.rank := by rw [full hA]; omega
  obtain ⟨S,hs,hp,hcost⟩ := best_set hA.posSemidef (Nat.le_add_right r s) hrk
  have hl := hh.on_set hA.posSemidef hp hs.le
  let τ := tailEigenvalueSum A hA.1 r
  have htau : 0 < τ := tailEigenvalueSum_pos hA.posSemidef (by omega)
  have hdiff : ((r:ℝ)+s+t-r)*((r:ℝ)+s+1-r) = ((s:ℝ)+t)*(s+1) := by ring
  push_cast at hcost
  rw [hdiff,show (r:ℝ)+s+t-(r+s)=t by ring] at hcost
  rw [U,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ htau
  apply le_trans _ hcost
  rw [mul_right_comm,mul_comm (x*τ)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

lemma bounded (r s : ℕ) (ht : 0 < t) : BddAbove (feasible r s t) :=
  ⟨U r s t,fun _ hx => pd_upper ht hx⟩

theorem upper (r s : ℕ) (ht : 0 < t) : W r s t ≤ U r s t :=
  csSup_le ⟨0,zero_feasible r s t⟩ fun _ hx => pd_upper ht hx

lemma nonneg (r s : ℕ) (ht : 0 < t) : 0 ≤ W r s t :=
  le_csSup (bounded r s ht) (zero_feasible r s t)

lemma pd_floor {A : Matrix (Fin (r+s+t)) (Fin (r+s+t)) ℂ}
    (hA : A.PosDef) (ht : 0 < t) (hh : Hard A (r+s) L) :
    L ≤ W r s t * tailEigenvalueSum A hA.1 r := by
  have hp := tailEigenvalueSum_pos hA.posSemidef (show r < A.rank by rw [full hA]; omega)
  rw [← div_le_iff₀ hp]
  exact le_csSup (bounded r s ht) ⟨A,hA,by rw [div_mul_cancel₀ _ hp.ne']; exact hh⟩

theorem floor {A : Matrix (Fin (r+s+t)) (Fin (r+s+t)) ℂ}
    (hA : A.PosSemidef) (ht : 0 < t) (hh : Hard A (r+s) L) :
    L ≤ W r s t * tailEigenvalueSum A hA.1 r := by
  let τ := tailEigenvalueSum A hA.1 r
  have hlim : Tendsto (fun z : ℝ => W r s t * (τ+z*((r+s+t:ℕ):ℝ))) (𝓝[>] 0)
      (𝓝 (W r s t*τ)) := by
    have hc : Continuous (fun z : ℝ => W r s t * (τ+z*((r+s+t:ℕ):ℝ))) := by fun_prop
    simpa using ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨C,hC,hCA,hτ⟩ := enlarge_tail hA r (show 0 < z from hz)
  exact (pd_floor hC ht (hh.mono hCA)).trans (mul_le_mul_of_nonneg_left hτ (nonneg r s ht))

/-- All PSD matrices, including dependent column choices. -/
theorem all_upper {A : Matrix (Fin (r+s+t)) (Fin (r+s+t)) ℂ}
    (hA : A.PosSemidef) (ht : 0 < t) (hh : Hard A (r+s) L) :
    L ≤ U r s t * tailEigenvalueSum A hA.1 r :=
  (floor hA ht hh).trans (mul_le_mul_of_nonneg_right (upper r s ht)
    (tailEigenvalueSum_nonneg hA r))

theorem psd_sup (r s : ℕ) (ht : 0 < t) :
    IsLUB {x : ℝ | ∃ (A : Matrix (Fin (r+s+t)) (Fin (r+s+t)) ℂ) (hA : A.PosSemidef),
      0 < tailEigenvalueSum A hA.1 r ∧ Hard A (r+s) (x*tailEigenvalueSum A hA.1 r)}
      (W r s t) := by
  constructor
  · rintro x ⟨A,hA,hτ,hh⟩
    exact le_of_mul_le_mul_right (floor hA ht hh) hτ
  intro b hb
  refine csSup_le ⟨0,zero_feasible r s t⟩ ?_
  rintro x ⟨A,hA,hh⟩
  exact hb ⟨A,hA.posSemidef,tailEigenvalueSum_pos hA.posSemidef
    (by rw [full hA]; omega),hh⟩

end
end RPC.Selection
