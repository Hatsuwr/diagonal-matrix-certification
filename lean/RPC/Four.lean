module
public import RPC.Support
public import RPC.Price
@[expose] public section
/-! Four explicit tangents, from the end of the path back to its start.
q is the value at trace 2τ in units of τ. d is the slope divided by q. -/
namespace RPC.Block
open Proof Matrix Real Finset
open scoped ComplexOrder
noncomputable section
variable {n r j : ℕ} {A R : Matrix (Fin n) (Fin n) ℂ} {τ : ℝ}

def q₁ : ℝ := 76/33
def d₁ : ℝ := 99/152
def q₂ : ℝ := 9513/2750
def d₂ : ℝ := 173679/169120
def q₃ : ℝ := 12229159064191/1925000000000
def d₃ : ℝ := 2808900239564727/1956665450270560
def q₄ : ℝ := 153421915827279721763/11550000000000000000
def d₄ : ℝ := 42336005638441844863611/24547506532364755482080

def weight (r j : ℕ) (τ : ℝ) := four r j (q₁*τ) (q₂*τ) (q₃*τ) (q₄*τ)

def slope (r j : ℕ) : ℝ := 3/4*((d₁+d₂+d₃)*r+d₄*j)

def lowerProd (r j : ℕ) (τ x : ℝ) :=
  four r j (factor (q₁*τ) d₁ (x/τ-2)) (factor (q₂*τ) d₂ (x/τ-2))
    (factor (q₃*τ) d₃ (x/τ-2)) (factor (q₄*τ) d₄ (x/τ-2))

lemma exp₁ : (3/2:ℝ) ≤ exp ((1-1/(23/10)^2)/2) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp₂ : (15789/10000:ℝ) ≤ exp ((1-1/(17/5)^2)/2) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp₃ : (16259/10000:ℝ) ≤ exp ((1-1/(6)^2)/2) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp₄ : (309/200:ℝ) ≤ exp ((1-1/(14)^2)*(7/16)) := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

set_option maxHeartbeats 1200000 in
theorem four_paths (hA : A.PosSemidef) (hR : R.PosSemidef) (hAR : (A-R).PosSemidef)
    (hr : 1 ≤ r) (ht : 0 < τ) (heq : tailEigenvalueSum A hA.1 r = τ)
    (hj : 7*r ≤ 8*(j+1)) :
    lowerProd r j τ (expectedResidualTrace (3*r+j) R) ≤ pathCost (fun _ => 1) (3*r+j) R := by
  have h1 := (start A).stage hA hr ht heq (e:=23/10) (a:=46/33*τ) (v:=3/2)
    (by norm_num) (by ring) (by norm_num) exp₁
  have h2 := h1.stage hA hr ht heq (e:=17/5) (a:=17/11*τ) (v:=15789/10000)
    (by norm_num) (by ring) (by norm_num) exp₂
  have h3 := h2.stage hA hr ht heq (e:=6) (a:=12/7*τ) (v:=16259/10000)
    (by norm_num) (by ring) (by norm_num) exp₃
  obtain ⟨u,h4⟩ := h3.last hj hA hr ht heq (e:=14) (a:=28/15*τ) (v:=309/200)
    (by norm_num) (by ring) (by norm_num) exp₄
  have hb := h4.paths hR hAR
  rw [show j+(r+(r+(r+0)))=3*r+j by omega] at hb
  set x := expectedResidualTrace (3*r+j) R
  have hl₁ : line (46/33*τ) (3/2) x = q₁*τ*(1+d₁*(x/τ-2)) := by
    unfold line q₁ d₁
    field_simp
    ring
  have hl₂ : line (17/11*τ) (15789/10000) (line (46/33*τ) ((3/2)^2) x) = q₂*τ*(1+d₂*(x/τ-2)) := by
    unfold line q₂ d₂
    field_simp
    ring
  have hl₃ : line (12/7*τ) (16259/10000) (line (17/11*τ) ((15789/10000)^2) (line (46/33*τ) ((3/2)^2) x)) = q₃*τ*(1+d₃*(x/τ-2)) := by
    unfold line q₃ d₃
    field_simp
    ring
  have hl₄ : line (28/15*τ) (309/200) (line (12/7*τ) ((16259/10000)^2) (line (17/11*τ) ((15789/10000)^2) (line (46/33*τ) ((3/2)^2) x))) = q₄*τ*(1+d₄*(x/τ-2)) := by
    unfold line q₄ d₄
    field_simp
    ring
  simp only [group,id_eq,one_mul,hl₁,hl₂,hl₃,hl₄] at hb
  exact hb
end
end RPC.Block
