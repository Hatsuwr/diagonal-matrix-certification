module

public import P10.GameNorm

@[expose] public section

/-! Compact action space for strict nuclear-loss games. A witness projector
replaces the need for a semicontinuity lemma for rank. -/
noncomputable section
open Matrix Finset Capture Capture.TraceNormBridge P10.Zero
open scoped ComplexOrder
namespace P10.Game
variable {I : Type} [Fintype I] [DecidableEq I]

def ball (l : ℕ) (R : ℝ) : Set (Matrix I I ℂ) :=
  {B | B.rank ≤ l ∧ traceNorm B ≤ R}

theorem norm_compact (R : ℝ) : IsCompact {B : Matrix I I ℂ | traceNorm B ≤ R} := by
  have hs : IsCompact {B : Matrix I I ℂ | ∀ i j, B i j ∈ Metric.closedBall 0 R} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply hs.of_isClosed_subset (isClosed_le trace_cont continuous_const)
  intro B hb i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (entry_le_norm _ _ _).trans hb

private def liftBall (l : ℕ) (R : ℝ) : Set (Matrix I I ℂ × Matrix I I ℂ) :=
  {x | x.2ᴴ = x.2 ∧ x.2 * x.2 = x.2 ∧ x.2 * x.1 = x.1 ∧
    x.2.trace.re ≤ (l:ℝ) ∧ traceNorm x.1 ≤ R}

theorem ball_compact (l : ℕ) (R : ℝ) : IsCompact (ball (I:=I) l R) := by
  have he : ball (I:=I) l R = Prod.fst '' liftBall (I:=I) l R := by
    ext B
    constructor
    · rintro ⟨hr,hb⟩
      obtain ⟨Q,hq,hp,hbq,hQr⟩ := projector B
      refine ⟨(B,Q),⟨hq.eq,hp,hbq,?_,hb⟩,rfl⟩
      change Q.trace.re ≤ _
      rw [trace_rank Q hp]
      exact_mod_cast hQr.trans hr
    · rintro ⟨⟨X,Q⟩,⟨_,hp,hx,ht,hb⟩,rfl⟩
      refine ⟨?_,hb⟩
      change Q.trace.re ≤ _ at ht
      change Q * X = X at hx
      rw [trace_rank Q hp] at ht
      have h := Matrix.rank_mul_le_left Q X
      rw [hx] at h
      exact h.trans (Nat.cast_le.mp ht)
  rw [he]
  apply IsCompact.image _ continuous_fst
  have hc : IsClosed (liftBall (I:=I) l R) := by
    let X := Matrix I I ℂ × Matrix I I ℂ
    have a : Continuous (fun x : X => x.1) := continuous_fst
    have b : Continuous (fun x : X => x.2) := continuous_snd
    exact (isClosed_eq b.matrix_conjTranspose b).inter
      ((isClosed_eq (b.matrix_mul b) b).inter
      ((isClosed_eq (b.matrix_mul a) a).inter
      ((isClosed_le (Complex.continuous_re.comp b.matrix_trace) (continuous_const (y:=(l:ℝ)))).inter
      (isClosed_le (trace_cont.comp a) (continuous_const (y:=R))))))
  apply ((norm_compact R).prod (norm_compact (l:ℝ))).of_isClosed_subset hc
  rintro ⟨B,Q⟩ ⟨hq,hp,_,ht,hb⟩
  refine ⟨hb,?_⟩
  have h : Q.PosSemidef := by
    have hn := Matrix.posSemidef_conjTranspose_mul_self Q
    change Qᴴ = Q at hq
    change Q * Q = Q at hp
    rwa [hq,hp] at hn
  change traceNorm Q ≤ _
  rwa [norm_psd Q h]

def win (A : Matrix I I ℂ) (r : ℕ) (ε : ℝ) : Set (Matrix I I ℂ) :=
  {B | traceNorm (A - B) ≤ (1+ε)*conventionalRankTail r A}

theorem win_closed (A : Matrix I I ℂ) (r : ℕ) (ε : ℝ) :
    IsClosed (win A r ε) :=
  isClosed_le (trace_cont.comp (continuous_const.sub continuous_id)) continuous_const

theorem win_bounded {A B : Matrix I I ℂ} {r : ℕ} {ε : ℝ}
    (hn : traceNorm A ≤ 1) (he : 0 ≤ ε) (hw : B ∈ win A r ε) :
    traceNorm B ≤ 2 + ε := by
  have ht : conventionalRankTail r A ≤ 1 := by
    have h := tail_le_loss (r:=r) A 0 (by simp)
    rw [sub_zero] at h
    exact h.trans hn
  have hb := trace_add (B-A) A
  rw [sub_add_cancel,← neg_sub A B,trace_neg] at hb
  change traceNorm _ ≤ _ at hw
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+ε by linarith)]

def feasible (D : Matrix I I ℂ) (l r : ℕ) (ε : ℝ) (correct : Prop) :=
  {B | B ∈ ball l (2+ε) ∧ (correct → B ∈ win D r ε)}

theorem feasible_compact (D : Matrix I I ℂ) (l r : ℕ) (ε : ℝ) (correct : Prop) :
    IsCompact (feasible D l r ε correct) := by
  by_cases h : correct
  · have hh : feasible D l r ε correct = ball l (2+ε) ∩ win D r ε := by
      ext B
      simp only [feasible,Set.mem_ofPred_eq,Set.mem_inter_iff,h,true_implies]
    rw [hh]
    exact (ball_compact l (2+ε)).inter_right (win_closed D r ε)
  · simpa [feasible,h] using ball_compact (I:=I) l (2+ε)

theorem bound_replacement {D B : Matrix I I ℂ} {l r : ℕ} {ε : ℝ} {correct : Prop}
    (hn : traceNorm D ≤ 1) (he : 0 ≤ ε) (hr : B.rank ≤ l)
    (hc : correct → B ∈ win D r ε) :
    ∃ C ∈ feasible D l r ε correct,
      ∀ A, traceNorm A ≤ 1 → B ∈ win A r ε → C ∈ win A r ε := by
  by_cases hb : traceNorm B ≤ 2+ε
  · exact ⟨B,⟨⟨hr,hb⟩,hc⟩,fun _ _ h => h⟩
  · refine ⟨0,⟨⟨by simp,by rw [trace_zero]; linarith⟩,?_⟩,?_⟩
    · intro h
      exact (hb (win_bounded hn he (hc h))).elim
    · intro A ha h
      exact (hb (win_bounded ha he h)).elim

#print axioms ball_compact
#print axioms feasible_compact
#print axioms bound_replacement
end P10.Game
