module
public import RPC.Whiten
@[expose] public section
namespace RPC.Application
open Matrix Real Proof Finset
open scoped ComplexOrder
noncomputable section

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {w : ℝ}

open Classical in
def ill (A : Matrix (Fin n) (Fin n) ℂ) (w : ℝ) (R : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  if Certified (regularized A w) (regularized (A-R) w) 1 then 0 else 1

lemma ill_risk (hA : A.PosSemidef) (hw : 0 < w) (k : ℕ) (ε τ : ℝ)
    (ht : (1+ε)*τ ≤ w) :
    expectation (ill A w) k A ≤ expectation (failure ε τ) k A := by
  refine expectation_mono hA (fun R hR hAR => ?_) k
  unfold ill failure
  split
  · split <;> norm_num
  next h =>
    have hh : (1+ε)*τ < (trace R).re :=
      lt_of_not_ge (fun hh => h (stopping hR hAR hw (hh.trans ht)))
    rw [ite_eq_left hh]

theorem condition_2114 (hA : A.PosSemidef) (hw : 0 < w)
    (ht : (1+1/10)*tailEigenvalueSum A hA.1 100 ≤ w) :
    expectation (ill A w) (min n 2114) A ≤ 1/1000 :=
  (ill_risk hA hw _ _ _ ht).trans (run_2114 hA)

theorem condition_general {r : ℕ} {ε δ : ℝ} (hA : A.PosSemidef) (hw : 0 < w)
    (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ)
    (ht : (1+ε)*tailEigenvalueSum A hA.1 r ≤ w) :
    expectation (ill A w) (min n (2*r+⌈9*(10*(r:ℝ)-log δ)/ε⌉₊)) A ≤ δ :=
  (ill_risk hA hw _ _ _ ht).trans (single_run hA hr he he1 hd)

end
end RPC.Application
