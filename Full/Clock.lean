import Pile
open Finset
namespace Age
noncomputable section
set_option maxHeartbeats 800000

lemma q0sq (t : ℕ) : q t 0 ^ 2 ≤ 2 * (pile t).last 0 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [lstep, qstep]
    split
    next e =>
      have a := top_eq (valid t)
      rw [← e] at a
      nlinarith
    next => simp [ih]

lemma bound (t j : ℕ) : t ≤ (pile t).last j + q t 0 + j * q t 0 + j := by
  have m (i : ℕ) : q t i ≤ q t 0 := by
    rcases Nat.eq_zero_or_pos i with h|h
    · rw [h]
    exact (valid t).order _ _ h
  have a : excess t j ≤ j * q t 0 := by
    calc
      _ ≤ ∑ _i ∈ range j, q t 0 :=
        sum_le_sum fun i _ => Nat.le_trans (Nat.sub_le _ _) (m i)
      _ = _ := by simp
  have := m j
  have := above_le t j
  have := (valid t).balance j
  omega

lemma unbounded (j r : ℕ) : ∃ t, r ≤ q t j := by
  induction r with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨u, hu⟩ := ih
    by_contra! he
    have a (t : ℕ) (ht : u ≤ t) : (pile t).last j ≤ u := by
      induction t, ht using Nat.le_induction with
      | base => exact last_le _ _
      | succ t ht ih =>
        have b : r ≤ q t j := le_trans hu (qmono j ht)
        have c := he (t+1)
        rw [qstep] at c
        rw [lstep]; split_ifs at c ⊢ <;> omega
    let t := u + u + j + j + (j+1)^2 + (j+1)^2 + 1
    have b := bound t j
    have c := a t (by unfold t; omega)
    have d := q0sq t
    have e := last_le t 0
    have f := Nat.zero_le ((q t 0)^2)
    have g : 4*(j+1)*q t 0 ≤ (q t 0)^2 + 4*(j+1)^2 := by
      nlinarith [sq_nonneg ((q t 0:ℤ) - 2*((j:ℤ)+1))]
    nlinarith [show t = u + u + j + j + (j+1)^2 + (j+1)^2 + 1 from rfl]

def τ (r j : ℕ) := Nat.find (unbounded j r)

lemma time_iff {r j t : ℕ} : τ r j ≤ t ↔ r ≤ q t j :=
  ⟨fun h => le_trans (Nat.find_spec (unbounded j r)) (qmono j h), Nat.find_min' (unbounded j r)⟩

lemma time_zero (j : ℕ) : τ 0 j = 0 :=
  Nat.eq_zero_of_le_zero (time_iff.mpr (Nat.zero_le _))

lemma time_read {r j t : ℕ} : τ (r+1) j ≤ t ↔ j < C r t :=
  time_iff.trans (reads t j r)

lemma event (r j : ℕ) : ∃ t, τ (r+1) j = t+1 ∧ card t = j ∧ rank t = r := by
  have h := time_iff.mp (le_refl (τ (r+1) j))
  cases e : τ (r+1) j with
  | zero => rw [e] at h; change r+1 ≤ 0 at h; omega
  | succ t =>
    rw [e, qstep] at h
    have a : ¬ r+1 ≤ q t j := mt time_iff.mpr (by omega)
    refine ⟨t, rfl, ?_⟩
    split at h
    next b => unfold rank; rw [← b]; omega
    next => omega

lemma last_time (t j : ℕ) : (pile t).last j = τ (q t j) j := by
  induction t with
  | zero => exact (time_zero j).symm
  | succ t ih =>
    rw [lstep, qstep]
    split
    next h =>
      have a : τ (q t j+1) j ≤ t+1 := time_iff.mpr (by rw [qstep, if_pos h])
      have b : ¬τ (q t j+1) j ≤ t := mt time_iff.mp (by omega)
      omega
    next => simpa using ih

def gap (r j : ℕ) := τ (r+1) j - τ r j

lemma hit (r j : ℕ) : q (τ (r+1) j) j = r+1 := by
  obtain ⟨t, e, h, a⟩ := event r j
  unfold rank at a
  rw [e, qstep, if_pos h.symm, ← h, a]

lemma tau_add (r j : ℕ) : τ (r+1) j = τ r j + gap r j := by
  have a : τ r j ≤ τ (r+1) j := time_iff.mpr (by rw [hit]; omega)
  unfold gap; omega

lemma gap_eq (r j : ℕ) : gap r j = r+1+j+∑ i ∈ range j, (q (τ (r+1) j) i - (r+1)) := by
  obtain ⟨t, e, h, a⟩ := event r j
  have b := top_eq (valid t)
  unfold rank at a
  rw [last_time, a, h] at b
  have f : excess t j = j+∑ i ∈ range j, (q (τ (r+1) j) i - (r+1)) := by
    unfold excess
    conv_rhs => lhs; rw [show j = ∑ _i ∈ range j, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have m := mem_range.mp hi
    subst j
    have := earlier (valid t) m
    rw [e, qstep, if_neg m.ne]
    omega
  rw [f] at b
  unfold gap
  omega

lemma comp_eq (r j : ℕ) : S (r+1) (τ (r+2) j) = τ (r+1) j + (r+1) := by
  obtain ⟨t, e, h, a⟩ := event (r+1) j
  have b := top_eq (valid t)
  have f := mass t (card t) (r+1) (le_of_eq a)
  rw [e, st, if_neg (by omega : ¬ rank t < r+1)]
  unfold excess at b
  rw [last_time, show q t (card t) = r+1 from a] at b
  rw [← h]
  omega

lemma compose (r t : ℕ) : C (r+1) t ≤ C r (S (r+1) t) ∧
    C r (S (r+1) t) ≤ C (r+1) t + (r+2) := by
  constructor
  · by_contra! h
    have a := sm (r+1) (time_read.mpr h)
    rw [comp_eq] at a
    have b := time_read.mp (show τ (r+1) (C r (S (r+1) t)) ≤ S (r+1) t by omega)
    omega
  · let j := C (r+1) t
    have h : t ≤ τ (r+2) j := le_of_not_ge (mt time_read.mp (lt_irrefl _))
    have a := sm (r+1) h
    rw [comp_eq] at a
    obtain ⟨u, e, f, g⟩ := event r j
    have b := label u
    rw [g, f] at b
    have d := cm r a
    rw [e] at d
    have z := cl r (show u ≤ u+1+(r+1) by omega)
    unfold j at *
    omega

lemma distance (j : ℕ) {u v : ℕ} (h : u ≤ v) :
    (pile u).pos j + u ≤ (pile v).pos j + v := by
  induction v, h using Nat.le_induction with
  | base => exact le_rfl
  | succ v _ ih =>
    rw [pstep]; unfold move; split_ifs <;> omega

lemma gap_rank (j : ℕ) : Monotone (fun r => gap r j) := by
  apply monotone_nat_of_le_succ
  intro r
  obtain ⟨u, e, f, a⟩ := event r j
  obtain ⟨v, g, h, b⟩ := event (r+1) j
  have w : τ (r+1) j ≤ v := time_iff.mpr (by rw [← h]; exact ge_of_eq b)
  rw [e] at w
  have z := distance j w
  rw [pstep, last_time, show q u (card u) = r from a, f,
    show (pile u).pos j = 0 by rw [← f]; exact atTop _,
    show (pile v).pos j = 0 by rw [← h]; exact atTop _] at z
  simp only [move, if_true] at z
  change gap r j ≤ gap (r+1) j
  unfold gap; omega

lemma tau_label (r : ℕ) {i j : ℕ} (h : i ≤ j) : τ r i ≤ τ r j := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  exact time_iff.mpr (le_trans (time_iff.mp le_rfl) ((valid _).order _ _ e))

lemma gap_label (r : ℕ) {i j : ℕ} (h : i ≤ j) : gap r i + j ≤ gap r j + i := by
  rw [gap_eq, gap_eq]
  have a : (∑ l ∈ range i, (q (τ (r+1) i) l - (r+1))) ≤
      ∑ l ∈ range j, (q (τ (r+1) j) l - (r+1)) :=
    le_trans (sum_le_sum fun l _ => Nat.sub_le_sub_right (qmono l (tau_label (r+1) h)) (r+1))
      (sum_le_sum_of_subset (range_mono h))
  omega
