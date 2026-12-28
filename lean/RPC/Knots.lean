module
public import RPC.Book
@[expose] public section
/-! Rational lower tangents for the log of the inverse clock.
Each exponential comparison uses nine terms of its positive series. -/
namespace RPC.Schedule
open Real Finset
noncomputable section

lemma line1 : Valid (fun t => (0.67810312)+0.3136*t) := by
  intro e t he ht
  refine tangent (y:=56/44) (by norm_num) he ht (by norm_num) ?_
  have h1 := log_below (by norm_num : (0:ℝ) < 1+56/44) (k:=2) (a:=0.565315) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  have h2 := log_above (by norm_num : (0:ℝ) < 56/44) (k:=0) (a:=0.241164) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  push_cast at h1 h2
  linarith only [h1,h2,log_two_gt_d9,log_two_lt_d9]

lemma line2 : Valid (fun t => (0.64090882)+0.3721*t) := by
  intro e t he ht
  refine tangent (y:=61/39) (by norm_num) he ht (by norm_num) ?_
  have h1 := log_below (by norm_num : (0:ℝ) < 1+61/39) (k:=2) (a:=0.444687) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  have h2 := log_above (by norm_num : (0:ℝ) < 61/39) (k:=0) (a:=0.447314) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  push_cast at h1 h2
  linarith only [h1,h2,log_two_gt_d9,log_two_lt_d9]

lemma line3 : Valid (fun t => (0.57862167)+0.4356*t) := by
  intro e t he ht
  refine tangent (y:=66/34) (by norm_num) he ht (by norm_num) ?_
  have h1 := log_below (by norm_num : (0:ℝ) < 1+66/34) (k:=2) (a:=0.307486) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  have h2 := log_above (by norm_num : (0:ℝ) < 66/34) (k:=0) (a:=0.663296) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  push_cast at h1 h2
  linarith only [h1,h2,log_two_gt_d9,log_two_lt_d9]

lemma line4 : Valid (fun t => (0.48824962)+0.5041*t) := by
  intro e t he ht
  refine tangent (y:=71/29) (by norm_num) he ht (by norm_num) ?_
  have h1 := log_below (by norm_num : (0:ℝ) < 1+71/29) (k:=2) (a:=0.148422) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  have h2 := log_above (by norm_num : (0:ℝ) < 71/29) (k:=1) (a:=0.202238) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  push_cast at h1 h2
  linarith only [h1,h2,log_two_gt_d9,log_two_lt_d9]

lemma line5 : Valid (fun t => (0.36606322)+0.5776*t) := by
  intro e t he ht
  refine tangent (y:=76/24) (by norm_num) he ht (by norm_num) ?_
  have h1 := log_below (by norm_num : (0:ℝ) < 1+76/24) (k:=3) (a:=0.652327) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  have h2 := log_above (by norm_num : (0:ℝ) < 76/24) (k:=1) (a:=0.459534) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  push_cast at h1 h2
  linarith only [h1,h2,log_two_gt_d9,log_two_lt_d9]

lemma line6 : Valid (fun t => (0.20710857)+0.6561*t) := by
  intro e t he ht
  refine tangent (y:=81/19) (by norm_num) he ht (by norm_num) ?_
  have h1 := log_below (by norm_num : (0:ℝ) < 1+81/19) (k:=3) (a:=0.418712) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  have h2 := log_above (by norm_num : (0:ℝ) < 81/19) (k:=2) (a:=0.063717) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  push_cast at h1 h2
  linarith only [h1,h2,log_two_gt_d9,log_two_lt_d9]

lemma line7 : Valid (fun t => (0.00424532)+0.7396*t) := by
  intro e t he ht
  refine tangent (y:=86/14) (by norm_num) he ht (by norm_num) ?_
  have h1 := log_below (by norm_num : (0:ℝ) < 1+86/14) (k:=3) (a:=0.113330) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  have h2 := log_above (by norm_num : (0:ℝ) < 86/14) (k:=2) (a:=0.428997) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  push_cast at h1 h2
  linarith only [h1,h2,log_two_gt_d9,log_two_lt_d9]

lemma line8 : Valid (fun t => (-0.14308543)+0.7921*t) := by
  intro e t he ht
  refine tangent (y:=89/11) (by norm_num) he ht (by norm_num) ?_
  have h1 := log_below (by norm_num : (0:ℝ) < 1+89/11) (k:=4) (a:=0.565315) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  have h2 := log_above (by norm_num : (0:ℝ) < 89/11) (k:=3) (a:=0.011301) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  push_cast at h1 h2
  linarith only [h1,h2,log_two_gt_d9,log_two_lt_d9]

lemma line9 : Valid (fun t => (-0.31435849)+0.8464*t) := by
  intro e t he ht
  refine tangent (y:=92/8) (by norm_num) he ht (by norm_num) ?_
  have h1 := log_below (by norm_num : (0:ℝ) < 1+92/8) (k:=4) (a:=0.246862) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  have h2 := log_above (by norm_num : (0:ℝ) < 92/8) (k:=3) (a:=0.362907) (by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [sum_range_succ,Nat.factorial])
  push_cast at h1 h2
  linarith only [h1,h2,log_two_gt_d9,log_two_lt_d9]

theorem certified : ∃ b : ℝ → ℝ, Valid b ∧ ∀ r k : ℕ, 0 < (r:ℝ) → 3*r ≤ k →
    25*k ≤ 86*r → 86*r ≤ 25*k+25 →
      (2.645*r-0.92)+(1.482*r+0.258*k-0.75) ≤ area r k b := by
  have h0 := first
  have h1 := h0.next (c':=0.2358) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) line1
  have h2 := h1.next (c':=0.6358) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) line2
  have h3 := h2.next (c':=0.9809) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) line3
  have h4 := h3.next (c':=1.3193) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) line4
  have h5 := h4.next (c':=1.6624) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) line5
  have h6 := h5.next (c':=2.0249) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) line6
  have h7 := h6.next (c':=2.4295) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) line7
  have h8 := h7.next (c':=2.8063) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) line8
  have h9 := h8.next (c':=3.1542) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) line9
  obtain ⟨b,hb,_,h⟩ := h9
  refine ⟨b,hb,?_⟩
  intro r k hr hk hl hu
  refine le_trans ?_ (h _ _ hr hk)
  have hl' : 25*(k:ℝ) ≤ 86*r := by exact_mod_cast hl
  have hu' : 86*(r:ℝ) ≤ 25*k+25 := by exact_mod_cast hu
  unfold contribution
  linarith
end
end RPC.Schedule
