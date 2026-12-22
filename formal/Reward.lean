module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Erdos950Reward
open Finset
def previous (A : Finset ℝ) (x : ℝ) : Finset ℝ := A.filter (· < x)
def gain (A : Finset ℝ) (x : ℝ) : ℝ := ∑ y ∈ previous A x, 1 / (x + 1 - y)
def width (l b x : ℝ) := max b (max (b + l - x) (1 + x - l))
def credit (l b x : ℝ) := 1 / width l b x

theorem pairs (A : Finset ℝ) :
    2 * ∑ x ∈ A, ((previous A x).card : ℝ) = A.card * ((A.card : ℝ) - 1) := by
  let f (x y : ℝ) : ℝ := if y < x then 1 else 0
  let g (x y : ℝ) : ℝ := if y = x then 0 else 1
  have v (x : ℝ) : ((previous A x).card : ℝ) = ∑ y ∈ A, f x y := by
    simp [previous, f]
  have h (x y : ℝ) : f x y + f y x = g x y := by
    rcases lt_trichotomy y x with h|h|h
    · simp [f, g, h, h.ne, not_lt.mpr h.le]
    · simp [h, f, g]
    · simp [f, g, h, h.ne', not_lt.mpr h.le]
  have z (x : ℝ) (hx : x ∈ A) : ∑ y ∈ A, g x y = (A.card : ℝ) - 1 := by
    have e (y : ℝ) : g x y = 1 - (if y = x then 1 else 0 : ℝ) := by
      by_cases hy : y = x <;> simp [g,hy]
    simp_rw [e]
    rw [sum_sub_distrib]
    have r : (∑ y ∈ A, if y = x then (1:ℝ) else 0) = 1 := by
      rw [sum_eq_single_of_mem x hx (by intro y _ hne; simp [hne]), ite_eq_left rfl]
    rw [r]
    simp
  simp_rw [v]
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib, h]
  rw [sum_congr rfl z]
  simp
  ring


theorem narrow {x l b : ℝ} (hb : 0 < b) : credit l b x ≤ 1 / b := by
  exact one_div_le_one_div_of_le hb (le_max_left _ _)

theorem two {x y l b : ℝ} (hb : 0 < b) (hxy : x < y) :
    credit l b x + credit l b y ≤ 1 / b + 1 / (y + 1 - x) := by
  let a := width l b x
  let c := width l b y
  have ha : b ≤ a := le_max_left _ _
  have hc : b ≤ c := le_max_left _ _
  have ax : b + l - x ≤ a := le_trans (le_max_left _ _) (le_max_right _ _)
  have cy : 1 + y - l ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  have hd : 0 < y + 1 - x := by linarith
  have he : y + 1 - x ≤ a + c - b := by linarith
  have ha' : 0 < a := hb.trans_le ha
  have hc' : 0 < c := hb.trans_le hc
  have hi := hd.trans_le he
  change 1 / a + 1 / c ≤ _
  refine le_trans ?_ (add_le_add_right (one_div_le_one_div_of_le hd he) (1/b))
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc))
    (show 0 ≤ a + c by linarith)]

theorem local_count {A : Finset ℝ} {x R : ℝ} (hx : 0 ≤ x)
    (hy : ∀ y ∈ A, 0 ≤ y) (h : gain A x ≤ R) :
    ((previous A x).card : ℝ) ≤ (x + 1) * R := by
  have hp : 0 < x + 1 := by linarith
  rw [mul_comm, ← div_le_iff₀ hp]
  apply le_trans _ h
  have h0 : ((previous A x).card : ℝ) / (x + 1) =
      ∑ _y ∈ previous A x, 1 / (x + 1) := by
    simp [div_eq_mul_inv]
  rw [h0]
  exact sum_le_sum fun y hy' => by
    obtain ⟨ha,hb⟩ := mem_filter.mp hy'
    exact one_div_le_one_div_of_le (by linarith) (by linarith [hy y ha])

theorem tangent {b x : ℝ} (_hb : 0 < b) (hx : 0 < x) :
    2 * b - x ≤ b^2 * (1/x) := by
  field_simp
  nlinarith [sq_nonneg (b - x)]


theorem spread {A : Finset ℝ} {M b R : ℝ}
    (hb : 0 < b) (hD : 4 * (M+2) ≤ 5 * b)
    (hn : 2 ≤ (A.card : ℝ)) (hpos : ∀ x ∈ A, 0 ≤ x)
    (htop : ∀ x ∈ A, x < M)
    (hrow : ∀ x ∈ A, gain A x ≤ R)
    (hlast : (∑ x ∈ A, 1/(M+1-x)) ≤ R) :
    (A.card : ℝ) / b ≤ R := by
  let m := (A.card : ℝ)
  let s := ∑ x ∈ A, (x+1)
  have hm : 2 ≤ m := hn
  have hm' : 0 < m := by linarith
  by_contra! h
  change R < m / b at h
  have mass : b * m * (m-1) ≤ 2 * s * m := by
    have ub : (∑ x ∈ A, ((previous A x).card:ℝ)) ≤ s * (m / b) := by
      unfold s
      rw [sum_mul]
      exact sum_le_sum fun x hx =>
        (local_count (hpos x hx) hpos (hrow x hx)).trans
        (mul_le_mul_of_nonneg_left h.le (by linarith [hpos x hx]))
    rw [← mul_div_assoc, le_div_iff₀ hb] at ub
    have eq : 2 * ∑ x ∈ A, ((previous A x).card:ℝ) = m * (m-1) := pairs _
    rw [mul_assoc, ← eq]
    linarith
  have low : b * m ≤ 4 * s := by
    have h' : b*(m-1) ≤ 2*s := by
      apply le_of_mul_le_mul_right _ hm'
      linarith
    nlinarith
  have up : m*(2*b-(M+2))+s ≤ b^2 * R := by
    calc
      _ = ∑ x ∈ A, ((2*b-(M+2))+(x+1)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ A, b^2 * (1/(M+1-x)) := by
        apply sum_le_sum
        intro x hx
        have h' := tangent hb (show 0 < M+1-x by linarith [htop x hx])
        linarith
      _ ≤ b^2 * R := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hlast (sq_nonneg _)
  have hh : b^2 * R < b*m := by
    have hh := mul_lt_mul_of_pos_left ((lt_div_iff₀ hb).mp h) hb
    linarith
  linarith [mul_le_mul_of_nonneg_left hD hm'.le]


theorem capped {l b : ℝ} (hb : 0 < b) (A : Finset ℝ) :
    (∑ x ∈ A, credit l b x) ≤ (A.card : ℝ) / b := by
  calc
    _ ≤ ∑ _x ∈ A, 1 / b := sum_le_sum fun _ _ => narrow hb
    _ = _ := by simp [div_eq_mul_inv]

theorem last_step {A : Finset ℝ} {M b l R : ℝ}
    (hb : 0 < b) (hD : 4 * (M+2) ≤ 5 * b)
    (hpos : ∀ x ∈ A, 0 ≤ x) (htop : ∀ x ∈ A, x < M)
    (hrow : ∀ x ∈ A, gain A x ≤ R)
    (hlast : (∑ x ∈ A, 1/(M+1-x)) ≤ R) :
    (∑ x ∈ A, credit l b x) + credit l b M ≤ R + 1/b := by
  by_cases hn : 2 ≤ A.card
  · have j := spread hb hD (by exact_mod_cast hn) hpos htop hrow hlast
    exact add_le_add ((capped hb A).trans j) (narrow hb)
  by_cases h0 : A = ∅
  · subst A
    simp only [sum_empty, zero_add] at *
    linarith [narrow (l := l) (x := M) hb]
  have hn' : 0 < A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
  obtain ⟨x, rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  rw [sum_singleton] at hlast ⊢
  linarith [two (l := l) hb (htop x (mem_singleton_self _))]

theorem gain_nonneg (A : Finset ℝ) (x : ℝ) : 0 ≤ gain A x := by
  exact sum_nonneg fun y hy => by
    have h : y < x := (mem_filter.mp hy).2
    exact one_div_nonneg.mpr (by linarith)

theorem reward {A : Finset ℝ} {D b l R : ℝ} (ha : A.Nonempty)
    (hb : 0 < b) (hD : 4 * (D+2) ≤ 5 * b)
    (hs : ∀ x ∈ A, 0 ≤ x ∧ x ≤ D)
    (hr : ∀ x ∈ A, gain A x ≤ R) :
    (∑ x ∈ A, credit l b x) ≤ R + 1/b := by
  let M := A.max' ha
  have hm : M ∈ A := A.max'_mem ha
  have htop : ∀ x ∈ A.erase M, x < M := by
    intro x hx
    obtain ⟨hne,h⟩ := mem_erase.mp hx
    exact lt_of_le_of_ne (le_max' A x h) hne
  have eq (x : ℝ) (hx : x ≤ M) : previous (A.erase M) x = previous A x := by
    ext y
    simp [previous, and_assoc]
    exact fun h h' => ne_of_lt (lt_of_lt_of_le h' hx)
  rw [← sum_erase_add _ _ hm]
  apply last_step hb (by linarith [(hs M hm).2]) (fun x hx => (hs x (mem_of_mem_erase hx)).1) htop
  · intro x hx
    unfold gain
    rw [eq x (htop x hx).le]
    exact hr x (mem_of_mem_erase hx)
  · have er : A.erase M = previous A M := by
      rw [← eq _ le_rfl]
      exact (filter_true_of_mem htop).symm
    rw [er]
    exact hr M hm


def past (B : Finset ℝ) (D : ℝ) := ∑ x ∈ B, 1 / (D + 1 - x)

theorem past_le {B : Finset ℝ} {M D : ℝ} (hd : M ≤ D) (hx : ∀ x ∈ B, x ≤ M) :
    past B D ≤ past B M := by
  apply sum_le_sum
  intro y hy
  exact one_div_le_one_div_of_le (by linarith [hx y hy]) (by linarith)

theorem split_gain {A B : Finset ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hs : ∀ y ∈ A, 0 ≤ y) (ht : ∀ y ∈ B, y < 0) :
    gain (A ∪ B) x = gain A x + past B x := by
  have hd : Disjoint (previous A x) B := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    exact not_lt.mpr (hs y (mem_filter.mp hy).1) (ht y hy')
  have e : previous (A ∪ B) x = previous A x ∪ B := by
    ext y
    simp only [previous, mem_union, mem_filter]
    constructor
    · rintro ⟨h|h, hy⟩
      · exact Or.inl ⟨h,hy⟩
      · exact Or.inr h
    · rintro (⟨h,hy⟩|h)
      · exact ⟨Or.inl h,hy⟩
      · exact ⟨Or.inr h,(ht y h).trans_le hx⟩
  unfold gain past
  rw [e, sum_union hd]

theorem empty_window {B : Finset ℝ} {H D R : ℝ}
    (hH : 0 < H) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (ht : ∀ y ∈ B, y ≤ -H) (hr : ∀ y ∈ B, gain B y ≤ R) :
    past B D ≤ R + 1/H := by
  rcases B.eq_empty_or_nonempty with h|h
  · subst B
    simp only [past, sum_empty]
    positivity
  let M := B.max' h
  have hm : M ∈ B := B.max'_mem h
  have htop : ∀ y ∈ B.erase M, y ≤ M :=
    fun y hy => le_max' B y (mem_of_mem_erase hy)
  have he : B.erase M = previous B M := by
    ext y
    simp only [mem_erase, previous, mem_filter]
    exact ⟨fun ⟨h',hy⟩ => ⟨hy, lt_of_le_of_ne (le_max' _ _ hy) h'⟩,
      fun ⟨hy,h'⟩ => ⟨h'.ne,hy⟩⟩
  have hx : past (B.erase M) M ≤ R := by rw [he]; exact hr M hm
  have hy : M ≤ D := by linarith [ht M hm]
  have e : past B D = past (B.erase M) D + 1 / (D+1-M) :=
    (sum_erase_add _ (fun y => 1 / (D+1-y)) hm).symm
  rw [e]
  exact add_le_add ((past_le hy htop).trans hx)
    (one_div_le_one_div_of_le hH (by linarith [ht M hm]))

theorem transfer {A B : Finset ℝ} {D b l H R : ℝ}
    (hb : 0 < b) (hH : 0 < H) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hwide : 4 * (D+2) ≤ 5 * b)
    (hs : ∀ x ∈ A, 0 ≤ x ∧ x ≤ D)
    (ht : ∀ y ∈ B, y ≤ -H)
    (hr : ∀ p ∈ A ∪ B, gain (A ∪ B) p ≤ R) :
    past B D + (∑ x ∈ A, credit l b x) ≤ R + 1/H + 1/b := by
  rcases A.eq_empty_or_nonempty with h|h
  · subst A
    rw [empty_union] at hr
    rw [sum_empty, add_zero]
    exact (empty_window hH hD hR ht hr).trans (le_add_of_nonneg_right (by positivity))
  have hg (x : ℝ) (hx : x ∈ A) : gain A x ≤ R - past B D := by
    obtain ⟨h0,h1⟩ := hs x hx
    have hl := hr x (mem_union_left _ hx)
    have hneg : ∀ y ∈ B, y < 0 := fun y hy => by linarith [ht y hy]
    rw [split_gain h0 (fun y hy => (hs y hy).1) hneg] at hl
    have hle := past_le h1 (B := B) (fun y hy => (hneg y hy).le.trans h0)
    linarith
  linarith [reward (l := l) h hb hwide hs hg, one_div_pos.mpr hH]

end Erdos950Reward
