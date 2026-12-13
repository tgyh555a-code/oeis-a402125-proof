import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

open Finset
namespace Age
noncomputable section
set_option maxHeartbeats 800000

-- Labels and positions start at zero. The clock starts at one.
structure State where
  pos : ℕ → ℕ
  last : ℕ → ℕ
  count : ℕ → ℕ

def top (s : State) := Function.invFun s.pos 0
def move (d p : ℕ) := if p = 0 then d else if p ≤ d then p-1 else p
def step (t : ℕ) (s : State) : State where
  pos i := move (t+1 - s.last (top s)) (s.pos i)
  last i := if i = top s then t+1 else s.last i
  count i := if i = top s then s.count i + 1 else s.count i

def pile : ℕ → State
  | 0 => ⟨id, fun _ => 0, fun _ => 0⟩
  | t+1 => step t (pile t)

def q (t i : ℕ) := (pile t).count i
def card (t : ℕ) := top (pile t)
def rank (t : ℕ) := q t (card t)

lemma move_bij (d : ℕ) : Function.Bijective (move d) := by
  constructor
  · intro x y e
    unfold move at e
    split_ifs at e <;> omega
  · intro p
    rcases lt_trichotomy p d with h|h|h
    · exact ⟨p+1, by simp [move, show p+1 ≤ d by omega]⟩
    · exact ⟨0, by simp [move, h]⟩
    · exact ⟨p, by simp [move, show p ≠ 0 by omega, not_le.mpr h]⟩

lemma bij (t : ℕ) : Function.Bijective (pile t).pos := by
  induction t with
  | zero => exact Function.bijective_id
  | succ t ih => exact (move_bij _).comp ih

lemma atTop (t : ℕ) : (pile t).pos (card t) = 0 :=
  Function.rightInverse_invFun (bij t).2 _

lemma off {t i : ℕ} (h : i ≠ card t) : (pile t).pos i ≠ 0 :=
  fun e => h ((bij t).1 (e.trans (atTop t).symm))

lemma move_lt {x y d : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    move d x < move d y ↔ x < y := by
  unfold move
  split_ifs <;> omega

lemma qstep (t i : ℕ) : q (t+1) i = q t i + if i = card t then 1 else 0 := by
  simp only [q, card, pile, step]
  split_ifs <;> omega

lemma lstep (t i : ℕ) : (pile (t+1)).last i =
    if i = card t then t+1 else (pile t).last i := rfl
lemma pstep (t i : ℕ) : (pile (t+1)).pos i =
    move (t+1-(pile t).last (card t)) ((pile t).pos i) := rfl

lemma last_le (t i : ℕ) : (pile t).last i ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih => rw [lstep]; split <;> omega

def excess (t i : ℕ) := ∑ h ∈ range i, (q t h - q t i)
def above (t i : ℕ) := ∑ h ∈ range i, if (pile t).pos h < (pile t).pos i then 1 else 0

structure Valid (t : ℕ) : Prop where
  order : ∀ i j, i < j → q t j ≤ q t i
  tie : ∀ i j, i < j → q t j = q t i → (pile t).pos i < (pile t).pos j
  balance : ∀ i, (pile t).pos i + t = (pile t).last i + q t i + excess t i + above t i

lemma above_le (t i : ℕ) : above t i ≤ i := by
  have h : above t i ≤ ∑ _h ∈ range i, (1:ℕ) := by
    apply sum_le_sum
    intros; split <;> omega
  simpa using h

lemma earlier {t : ℕ} (v : Valid t) {i : ℕ} (h : i < card t) : q t (card t) < q t i := by
  have a := v.order i _ h
  by_contra! hn
  have b := v.tie i _ h (by omega)
  rw [atTop] at b
  omega

lemma top_eq {t : ℕ} (v : Valid t) :
    t = (pile t).last (card t) + q t (card t) + excess t (card t) := by
  simpa [above, atTop] using v.balance (card t)

lemma passes {t : ℕ} (v : Valid t) {i : ℕ} (hi : i < card t) :
    (pile t).pos i ≤ t+1-(pile t).last (card t) := by
  have a : excess t i + i ≤ ∑ h ∈ range i, (q t h - q t (card t)) := by
    have z : i = ∑ _h ∈ range i, (1:ℕ) := by simp
    unfold excess
    conv_lhs => rhs; rw [z]
    rw [← sum_add_distrib]
    refine sum_le_sum fun h hh => ?_
    have := v.order h i (mem_range.mp hh)
    have := earlier v hi
    omega
  have b : (∑ h ∈ range (i+1), (q t h - q t (card t))) ≤ excess t (card t) :=
    sum_le_sum_of_subset (range_mono hi)
  rw [sum_range_succ] at b
  have := v.balance i
  have := top_eq v
  have := above_le t i
  have := last_le t i
  omega

lemma next_before {t : ℕ} (v : Valid t) {i : ℕ} (hi : i < card t) :
    (pile (t+1)).pos i < (pile (t+1)).pos (card t) := by
  rw [pstep, pstep, atTop]
  have a := passes v hi
  have b := off hi.ne
  simp only [move, if_neg b, if_pos a, if_true]
  omega

lemma excl_step {t i : ℕ} (v : Valid t) (hi : i ≠ card t) :
    excess (t+1) i = excess t i + if card t < i then 1 else 0 := by
  have a : (∑ h ∈ range i, if h = card t then 1 else (0:ℕ)) =
      if card t < i then 1 else 0 := by simp
  unfold excess
  rw [← a, ← sum_add_distrib]
  refine sum_congr rfl fun h hh => ?_
  have := v.order h i (mem_range.mp hh)
  rw [qstep, qstep, if_neg hi]
  split_ifs <;> omega

lemma ab_step {t i : ℕ} (_v : Valid t) (hi : i ≠ card t) :
    above (t+1) i + (if card t < i ∧ (pile t).pos i ≤ t+1-(pile t).last (card t)
      then 1 else 0) = above t i := by
  let d := t+1-(pile t).last (card t)
  have a : (∑ h ∈ range i, if h = card t then
      (if (pile t).pos i ≤ d then 1 else 0) else (0:ℕ)) =
      if card t < i ∧ (pile t).pos i ≤ d then 1 else 0 := by
    simp [ite_and]
  unfold above
  rw [← a, ← sum_add_distrib]
  refine sum_congr rfl fun h hh => ?_
  rw [pstep, pstep]
  have b := off hi
  by_cases e : h = card t
  · subst h
    rw [atTop]
    change (if move d 0 < move d ((pile t).pos i) then _ else _) + _ = _
    unfold move
    split_ifs <;> omega
  · simp only [if_neg e, add_zero, move_lt (off e) b]

lemma valid (t : ℕ) : Valid t := by
  induction t with
  | zero =>
    constructor
    · intros; exact Nat.le_refl _
    · intro i j h _; exact h
    · intro i
      have a : above 0 i = i := by
        unfold above
        rw [sum_congr (g := fun _ => (1:ℕ)) rfl (by
          intro h hh
          exact if_pos (mem_range.mp hh))]
        simp
      simp [a, excess, q, pile]
  | succ t v =>
    constructor
    · intro i j h
      have a := v.order i j h
      rw [qstep, qstep]
      by_cases hj : j = card t
      · subst j; have := earlier v h; split_ifs <;> omega
      · split_ifs <;> omega
    · intro i j h e
      rw [qstep, qstep] at e
      have a := v.order i j h
      by_cases hj : j = card t
      · subst j; exact next_before v h
      have hi : i ≠ card t := by split_ifs at e <;> omega
      rw [pstep, pstep, move_lt (off hi) (off hj)]
      apply v.tie i j h
      split_ifs at e; omega
    · intro i
      by_cases hi : i = card t
      · subst i
        have A : above (t+1) (card t) = card t := by
          unfold above
          rw [sum_congr (g := fun _ => (1:ℕ)) rfl (by
            intro h hh
            exact if_pos (next_before v (mem_range.mp hh)))]
          simp
        have B : excess (t+1) (card t) + card t = excess t (card t) := by
          have z : card t = ∑ _h ∈ range (card t), (1:ℕ) := by simp
          unfold excess
          conv_lhs => rhs; rw [z]
          rw [← sum_add_distrib]
          refine sum_congr rfl fun h hh => ?_
          have hlt := mem_range.mp hh
          have := earlier v hlt
          rw [qstep, qstep, if_neg hlt.ne, if_pos rfl]
          omega
        rw [A, pstep, atTop, lstep, qstep, if_pos rfl, if_pos rfl]
        have := top_eq v
        have := last_le t (card t)
        simp only [move, if_true]
        omega
      · have a := ab_step v hi
        have b := v.balance i
        have c := off hi
        have g : i < card t → (pile t).pos i ≤ t+1-(pile t).last (card t) := passes v
        rw [pstep, lstep, qstep, if_neg hi, if_neg hi, excl_step v hi]
        unfold move
        split_ifs at a ⊢ <;> omega

def C (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => C r t + if rank t = r then 1 else 0

def S (r t : ℕ) := ∑ k ∈ range r, C k t

lemma qmono (i : ℕ) : Monotone (fun t => q t i) := by
  apply monotone_nat_of_le_succ
  intro t
  change q t i ≤ q (t+1) i
  rw [qstep]; omega

lemma reads (t i r : ℕ) : r < q t i ↔ i < C r t := by
  induction t generalizing i r with
  | zero => simp [q, pile, C]
  | succ t ih =>
    rw [qstep, C]
    have h : card t = C (rank t) t := by
      have a : ¬card t < C (rank t) t := by
        rw [← ih]
        exact lt_irrefl _
      have b : ∀ i < card t, i < C (rank t) t :=
        fun i hi => (ih i _).mp (earlier (valid t) hi)
      by_contra! e
      exact lt_irrefl _ (b _ (by omega))
    specialize ih i r
    by_cases e : i = card t
    · have a : q t i = rank t := by rw [e]; rfl
      have b : rank t = r → i = C r t := fun hr => e.trans (hr ▸ h)
      split_ifs <;> omega
    · have b : rank t = r → card t = C r t := fun hr => hr ▸ h
      split_ifs <;> omega

lemma label (t : ℕ) : card t = C (rank t) t := by
  have a : ¬card t < C (rank t) t := by rw [← reads]; exact lt_irrefl _
  have b : ∀ i < card t, i < C (rank t) t :=
    fun i hi => (reads t i _).mp (earlier (valid t) hi)
  by_contra! e
  exact lt_irrefl _ (b _ (by omega))

lemma ss (r t : ℕ) : S (r+1) t = S r t + C r t := sum_range_succ _ _

lemma st (r t : ℕ) : S r (t+1) = S r t + if rank t < r then 1 else 0 := by
  simp [S, C, sum_add_distrib]

lemma cm (r : ℕ) : Monotone (C r) := by
  apply monotone_nat_of_le_succ
  intro t; rw [C]; omega

lemma sm (r : ℕ) : Monotone (S r) := by
  apply monotone_nat_of_le_succ
  intro t; rw [st]; omega

lemma sl (r : ℕ) {u v : ℕ} (h : u ≤ v) : S r v + u ≤ S r u + v := by
  induction v, h using Nat.le_induction with
  | base => exact le_rfl
  | succ v _ ih => rw [st]; split <;> omega

lemma sz (r : ℕ) : S r 0 = 0 := by simp [S, C]

lemma sle (r t : ℕ) : S r t ≤ t := by
  have a := sl r (Nat.zero_le t)
  rw [sz] at a
  omega

lemma cl (r : ℕ) {u v : ℕ} (h : u ≤ v) : C r v + u ≤ C r u + v := by
  have := sm r h
  have a := sl (r+1) h
  rw [ss, ss] at a
  omega

lemma cle (r t : ℕ) : C r t ≤ t := by
  have := cl r (Nat.zero_le t)
  rw [C] at this; omega

lemma mass (t j r : ℕ) (h : q t j ≤ r) :
    t = S r t + ∑ i ∈ range j, (q t i - r) := by
  induction t with
  | zero => simp [S, C, q, pile]
  | succ t ih =>
    have h0 := qmono j (Nat.le_succ t)
    change q t j ≤ q (t+1) j at h0
    specialize ih (le_trans h0 h)
    rw [st]
    have b : r ≤ rank t → card t < j := by
      intro hr
      by_contra! hj
      have a : q (t+1) (card t) ≤ q (t+1) j := by
        rcases hj.eq_or_lt with e|e
        · rw [e]
        exact (valid _).order _ _ e
      rw [qstep, if_pos rfl] at a
      unfold rank at hr; omega
    have stepE (i : ℕ) : q (t+1) i - r = (q t i - r) +
        if i = card t then (if r ≤ rank t then 1 else 0) else 0 := by
      rw [qstep]; by_cases hi : i = card t
      · subst i; unfold rank; split_ifs <;> omega
      · simp [hi]
    simp only [stepE, sum_add_distrib, sum_ite_eq', mem_range]
    split_ifs <;> omega

lemma full (t r : ℕ) (h : t ≤ r) : S r t = t := by
  induction t with
  | zero => exact sz r
  | succ t ih =>
    have e := cle (rank t) t
    have a : rank t < t+1 := by
      have b : ∀ i, q t i ≤ t := by
        intro i
        clear ih e h
        induction t with
        | zero => exact Nat.le_refl 0
        | succ t ih => rw [qstep]; split <;> omega
      exact Nat.lt_succ_of_le (b _)
    rw [st, if_pos (show rank t < r by omega), ih (by omega)]
