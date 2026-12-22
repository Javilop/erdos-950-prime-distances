module
public import Reward

public section
noncomputable section
namespace Audit950
open Erdos950Reward Finset

theorem credit_pair {x y b l : ℝ} (hb : 0 < b) (h : x < y) :
    1 / max b (max (b + l - x) (1 + x - l)) +
    1 / max b (max (b + l - y) (1 + y - l)) ≤ 1 / b + 1 / (y + 1 - x) :=
  two (l := l) hb h

theorem large {A : Finset ℝ} {M b R : ℝ} (hb : 0 < b)
    (hD : 4 * (M+2) ≤ 5 * b) (hc : 2 ≤ (A.card : ℝ))
    (h0 : ∀ x ∈ A, 0 ≤ x) (hm : ∀ x ∈ A, x < M)
    (h : ∀ x ∈ A, (∑ y ∈ A.filter (· < x), 1 / (x + 1 - y)) ≤ R)
    (h' : (∑ x ∈ A, 1/(M+1-x)) ≤ R) :
    (A.card : ℝ) / b ≤ R :=
  spread hb hD hc h0 hm h h'

theorem finite {A B : Finset ℝ} {D b l H R : ℝ}
    (hb : 0 < b) (hH : 0 < H) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hw : 4 * (D+2) ≤ 5 * b)
    (hs : ∀ x ∈ A, 0 ≤ x ∧ x ≤ D)
    (ht : ∀ y ∈ B, y ≤ -H)
    (hr : ∀ p ∈ A ∪ B, (∑ q ∈ (A ∪ B).filter (· < p), 1 / (p + 1 - q)) ≤ R) :
    (∑ q ∈ B, 1 / (D + 1 - q)) +
      (∑ x ∈ A, 1 / max b (max (b + l - x) (1 + x - l))) ≤ R + 1/H + 1/b :=
  transfer (l := l) hb hH hD hR hw hs ht hr

end Audit950

#print axioms Erdos950Reward.pairs
#print axioms Erdos950Reward.narrow
#print axioms Erdos950Reward.two
#print axioms Erdos950Reward.local_count
#print axioms Erdos950Reward.tangent
#print axioms Erdos950Reward.spread
#print axioms Erdos950Reward.capped
#print axioms Erdos950Reward.last_step
#print axioms Erdos950Reward.gain_nonneg
#print axioms Erdos950Reward.reward
#print axioms Erdos950Reward.past_le
#print axioms Erdos950Reward.split_gain
#print axioms Erdos950Reward.empty_window
#print axioms Erdos950Reward.transfer
#print axioms Audit950.credit_pair
#print axioms Audit950.large
#print axioms Audit950.finite
