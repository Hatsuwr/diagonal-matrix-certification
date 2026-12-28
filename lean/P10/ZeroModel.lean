module

public import P10.ZeroProjection

@[expose] public section

/-! Diagonal model, arbitrary top set, and support semantics. The rank is
the cardinality of T. The distinguished threshold c is attained in T,
allowing equal weights on either side of its boundary. -/
noncomputable section
open Matrix Finset Capture TraceNormBridge UpperUnreadMatrix
open scoped ComplexOrder
namespace P10.Zero

abbrev Mask (I : Type) := Finset (Finset I)
variable {I : Type} [Fintype I] [DecidableEq I]

structure Top (d : I → ℝ) (T : Finset I) (c : ℝ) : Prop where
  nn : ∀ i, 0 ≤ d i
  total : ∑ i, d i = 1
  inside : ∀ i ∈ T, c ≤ d i
  outside : ∀ i ∉ T, d i ≤ c
  attained : ∃ i ∈ T, d i = c

structure Input (d : I → ℝ) (A : Matrix I I ℂ) : Prop where
  psd : A.PosSemidef
  diag : ∀ i, A i i = (d i : ℂ)

def IsReal (A : Matrix I I ℂ) : Prop := ∀ i j, (A i j).im = 0

def Within (A : Matrix I I ℂ) (H : Mask I) : Prop :=
  ∀ i j, i ≠ j → A i j ≠ 0 → ({i,j} : Finset I) ∈ H

def Isolated (A : Matrix I I ℂ) (T : Finset I) : Prop :=
  ∀ j ∈ T, ∀ i, i ≠ j → A i j = 0

def gamma (d : I → ℝ) (T : Finset I) := ∑ i ∈ T, d i
def keep (d : I → ℝ) (T : Finset I) := UpperResidual.cleanOutput d T

def TopHit (d : I → ℝ) (T : Finset I) (H : Mask I) : Prop :=
  ∃ i ∈ T, ∃ j, i ≠ j ∧ 0 < d i ∧ 0 < d j ∧ ({i,j} : Finset I) ∈ H

/-- A normalized eigenvector need not be selected. This homogeneous
strict Rayleigh test is equivalent to the leading eigenvalue test. -/
def High (A : Matrix I I ℂ) (c : ℝ) (x : I → ℂ) : Prop :=
  c * (star x ⬝ᵥ x).re < (star x ⬝ᵥ A *ᵥ x).re

def ResidualHit (d : I → ℝ) (T : Finset I) (c : ℝ) (H : Mask I) : Prop :=
  ∃ A : Matrix I I ℂ, Input d A ∧ Isolated A T ∧ Within A H ∧
    ∃ x : I → ℂ, (∀ i ∈ T, x i = 0) ∧ High A c x

def Dangerous (d : I → ℝ) (T : Finset I) (c : ℝ) (H : Mask I) : Prop :=
  TopHit d T H ∨ ResidualHit d T c H

/-- A single family of real PSD completions on the mask. Each rank-capped
complex output succeeds on at most one member. -/
def Hard (d : I → ℝ) (T : Finset I) (H : Mask I) : Prop :=
  ∃ F : ℕ → Matrix I I ℂ,
    (∀ m, Input d (F m) ∧ IsReal (F m) ∧ Within (F m) H) ∧
    ∀ B : Matrix I I ℂ, B.rank ≤ T.card → ∀ m l, Success T.card (F m) B →
      Success T.card (F l) B → m = l

variable {d : I → ℝ} {T : Finset I} {c : ℝ} {A : Matrix I I ℂ}

omit [DecidableEq I] in
theorem Top.c_nn (h : Top d T c) : 0 ≤ c := by
  obtain ⟨i,_,hi⟩ := h.attained
  exact (h.nn i).trans_eq hi

omit [DecidableEq I] in
theorem Input.trace (hA : Input d A) (h : Top d T c) : A.trace.re = 1 := by
  simpa [Matrix.trace,Matrix.diag_apply,Complex.re_sum,hA.diag] using h.total

theorem reference (h : Top d T c) : Input d (diagR d) := by
  refine ⟨Matrix.PosSemidef.diagonal ?_,fun _ => Matrix.diagonal_apply_eq _ _⟩
  intro i
  exact Complex.zero_le_real.mpr (h.nn i)

omit [Fintype I] in
theorem reference_isolated (d : I → ℝ) (T : Finset I) : Isolated (diagR d) T :=
  fun _ _ _ hij => Matrix.diagonal_apply_ne _ hij

omit [Fintype I] in
theorem reference_real (d : I → ℝ) : IsReal (diagR d) := by
  intro i j
  by_cases h : i = j <;> simp [diagR,h]

theorem keep_rank (d : I → ℝ) (T : Finset I) : (keep d T).rank ≤ T.card :=
  UpperIntegrated.cleanOutput_rank_le d T

theorem keep_loss (h : Top d T c) (hA : Input d A) (hi : Isolated A T) :
    traceNorm (A-keep d T) = 1-gamma d T := by
  rw [← nuclear_eq_traceNorm,keep,UpperResidual.clean_loss A hA.psd d T hA.diag hi,hA.trace h]
  rfl

theorem trace_diag (Q : Matrix I I ℂ) (d : I → ℝ) :
    (Q*diagR d).trace.re = Capture.diagMass Q d := by
  rw [diagR,Matrix.trace,Complex.re_sum,Capture.diagMass]
  exact sum_congr rfl fun i _ => by simp [Matrix.mul_diagonal,mul_comm]

theorem ref_upper (h : Top d T c) {Q : Matrix I I ℂ} (hq : Proj T.card Q) :
    (Q*diagR d).trace.re ≤ gamma d T := by
  rw [trace_diag]
  exact Capture.top_mass Q hq.herm hq.idem d T hq.rk c h.c_nn h.inside h.outside

theorem reference_success (h : Top d T c) : Success T.card (diagR d) (keep d T) := by
  have hD := reference h
  rw [Success,keep_loss h hD (reference_isolated d T),← hD.trace h]
  exact (capture_test _ hD.psd _ _).mpr fun _ hq => ref_upper h hq

theorem zero_row (hA : Input d A) (i : I) (hi : d i = 0) (j : I) : A i j = 0 := by
  obtain ⟨S,hS,hSS⟩ := root_psd A hA.psd
  have he : A = S*Sᴴ := by rw [hS,hSS]
  have ht : ∑ l, Complex.normSq (S i l) = d i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,← hA.diag,he,Matrix.mul_apply]
    exact sum_congr rfl fun l _ => by rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj]
  have hz (l : I) : S i l = 0 := by
    have hl := single_le_sum (f := fun l => Complex.normSq (S i l))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ l)
    rw [ht,hi] at hl
    exact Complex.normSq_eq_zero.mp (le_antisymm hl (Complex.normSq_nonneg _))
  rw [he,Matrix.mul_apply]
  simp [hz]

theorem within_support (A : Matrix I I ℂ) : Within A (unorderedHits A) := by
  intro i j hij hne
  exact mem_image.mpr ⟨(i,j),(hit_mem_iff A (i,j)).mpr ⟨hij,hne⟩,rfl⟩

theorem isolated_of_no_top (h : Top d T c) (hA : Input d A) {H : Mask I}
    (hsub : Within A H) (hn : ¬TopHit d T H) : Isolated A T := by
  intro i hi j hji
  by_contra hji'
  have hij' : A i j ≠ 0 := fun h₀ => hji' (hermitian_zero_swap A hA.psd.isHermitian i j h₀)
  have hpi : 0 < d i := (h.nn i).lt_of_ne fun h₀ => hij' (zero_row hA i h₀.symm j)
  have hpj : 0 < d j := (h.nn j).lt_of_ne fun h₀ => hji' (zero_row hA j h₀.symm i)
  exact hn ⟨i,hi,j,hji.symm,hpi,hpj,hsub i j hji.symm hij'⟩

end P10.Zero
#print axioms P10.Zero.reference_success
#print axioms P10.Zero.isolated_of_no_top
