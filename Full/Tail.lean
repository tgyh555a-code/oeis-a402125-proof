import Clock
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace Age
noncomputable section
set_option maxHeartbeats 1500000

lemma span {a b k G : ℕ} (h : a ≤ b) (hg : gap b k ≤ G) :
    τ b k ≤ τ a k + (b-a)*G := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have h' : gap b k ≤ G := le_trans (gap_rank k (Nat.le_succ b)) hg
    specialize ih h'
    rw [tau_add b, show b+1-a = b-a+1 by omega, Nat.succ_mul]
    omega

lemma window {k u v r j G : ℕ} (hk : k ≤ j) (hu : u ≤ v)
    (h : q v k < r) (hg : gap r j ≤ G) :
    v ≤ u + (q v k - q u k + 1)*G := by
  have a : τ (q u k) k ≤ u := time_iff.mpr le_rfl
  have b : ¬τ (q v k + 1) k ≤ v := mt time_iff.mp (by omega)
  have c : q u k ≤ q v k := qmono k hu
  have d := gap_label r hk
  have z : gap (q v k + 1) k ≤ gap r k := gap_rank k h
  have e := span (k:=k) (G:=G) (show q u k ≤ q v k + 1 by omega) (by omega)
  rw [show q v k+1-q u k = q v k - q u k+1 by omega] at e
  omega

def D (m s : ℕ) := τ s (3*m) - τ s (2*m)

lemma diff (m s : ℕ) :
    D m (s+1) + gap s (2*m) = D m s + gap s (3*m) := by
  have := tau_label s (show 2*m ≤ 3*m by omega)
  have := tau_label (s+1) (show 2*m ≤ 3*m by omega)
  have := tau_add s (2*m)
  have := tau_add s (3*m)
  unfold D
  omega

lemma Dmono (m : ℕ) : Monotone (D m) := by
  apply monotone_nat_of_le_succ
  intro s
  have := diff m s
  have := gap_label s (show 2*m ≤ 3*m by omega)
  omega

lemma spread {s m r G : ℕ} (hs : s < r) (hg : gap (2*r) (3*m) = G)
    (small : G < m*r) :
    m * D m (s+1) ≤ (D m (s+1) - D m s)*G := by
  let u := τ (s+1) (2*m)
  let v := τ (s+1) (3*m)
  have uv : u ≤ v := tau_label _ (by omega)
  have gv : gap s (3*m) ≤ G := hg ▸ gap_rank (3*m) (show s ≤ 2*r by omega)
  let A (t k : ℕ) := q t k - (s+1)
  have mono (k : ℕ) : A u k ≤ A v k := Nat.sub_le_sub_right (qmono k uv) _
  have per (k : ℕ) (lo : m ≤ k) (hi : k < 2*m) :
      D m (s+1) ≤ (A v k - A u k + 1)*G := by
    have qlo : s+1 ≤ q u k := time_iff.mp (tau_label _ hi.le)
    have qhi : q v k < 2*r := by
      by_contra! bad
      have z : m*r ≤ ∑ l ∈ range (3*m), A v l := by
        calc
          _ = ∑ _l ∈ range m, r := by simp
          _ ≤ ∑ l ∈ range m, A v l := by
            refine sum_le_sum fun l hl => ?_
            have := (valid v).order l k (lt_of_lt_of_le (mem_range.mp hl) lo)
            unfold A; omega
          _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))
      rw [gap_eq] at gv
      unfold A v at z
      omega
    have e := window (show k ≤ 3*m by omega) uv qhi hg.le
    have := qmono k uv
    change q u k ≤ q v k at this
    change v-u ≤ _
    rw [show A v k - A u k = q v k - q u k by unfold A; omega]
    omega
  have B : m * D m (s+1) ≤ ((∑ k ∈ range (2*m), (A v k - A u k)) + m)*G := by
    calc
      _ = ∑ _k ∈ range m, D m (s+1) := by simp
      _ ≤ ∑ k ∈ range m, (A v (m+k) - A u (m+k) + 1)*G := by
        apply sum_le_sum
        intro k h; have := mem_range.mp h
        exact per _ (by omega) (by omega)
      _ ≤ _ := by
        rw [← sum_mul, sum_add_distrib, show 2*m = m+m by omega, sum_range_add]
        simp
        exact Nat.mul_le_mul_right _ (by omega)
  apply le_trans B
  apply Nat.mul_le_mul_right
  have a : (∑ k ∈ range (2*m), (A v k - A u k)) +
      (∑ k ∈ range (2*m), A u k) = ∑ k ∈ range (2*m), A v k := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun k _ => Nat.sub_add_cancel (mono k))
  have b : (∑ k ∈ range (2*m), A v k) ≤ ∑ k ∈ range (3*m), A v k :=
    sum_le_sum_of_subset (range_mono (by omega))
  have z := diff m s
  rw [gap_eq, gap_eq] at z
  unfold A u v at *
  omega

lemma block {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (small : gap (2*r) (3*m) < m*n) (hr : n ≤ r)
    (a : ℕ) (ha : a+n^2 ≤ r) : n*D m a ≤ D m (a+n^2) := by
  have aux (k : ℕ) (hk : a+k ≤ r) : k * D m a ≤ D m (a+k)*n := by
    induction k with
    | zero => simp
    | succ k ih =>
      specialize ih (by omega)
      have h := spread (show a+k < r by omega) (m:=m) rfl
        (lt_of_lt_of_le small (Nat.mul_le_mul_left _ hr))
      have f := le_trans h (Nat.mul_le_mul_left _ small.le)
      rw [← mul_assoc, mul_comm _ m, mul_assoc] at f
      have g := Nat.le_of_mul_le_mul_left f hm
      have l := Dmono m (show a ≤ a+k+1 by omega)
      have j := Dmono m (Nat.le_succ (a+k))
      have jj : D m (a+k)*n ≤ D m (a+k+1)*n := Nat.mul_le_mul_right n j
      rw [Nat.sub_mul] at g
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
  apply Nat.le_of_mul_le_mul_right _ hn
  convert aux (n^2) ha using 1
  ring

lemma big_gap (m n : ℕ) (hm : 0 < m) (hn : 6 ≤ n) :
    m*n ≤ gap (2*(5*n^2)) (3*m) := by
  by_contra! H
  have n2 : 1 ≤ n^2 := by nlinarith
  have h (a : ℕ) (ha : a+n^2 ≤ 5*n^2) :=
    block hm (show 0 < n by omega) H (by nlinarith) a ha
  have first : m ≤ D m 1 := by
    have a := diff m 0
    norm_num at a
    have := gap_label 0 (show 2*m ≤ 3*m by omega)
    omega
  have p : n^4*m ≤ D m (5*n^2) := by
    calc
      _ = n*(n*(n*(n*m))) := by ring
      _ ≤ n*(n*(n*(n*D m 1))) := by gcongr
      _ ≤ n*(n*(n*D m (1+n^2))) := by gcongr; exact h _ (by omega)
      _ ≤ n*(n*D m (1+n^2+n^2)) := by gcongr; exact h _ (by omega)
      _ ≤ n*D m (1+n^2+n^2+n^2) := by gcongr; exact h _ (by omega)
      _ ≤ D m (1+n^2+n^2+n^2+n^2) := h _ (by omega)
      _ ≤ _ := Dmono _ (by omega)
  have z : gap (5*n^2) (3*m) ≤ m*n :=
    le_trans (gap_rank _ (show 5*n^2 ≤ 2*(5*n^2) by omega)) H.le
  have y := span (Nat.zero_le _) z
  rw [time_zero, Nat.sub_zero, zero_add] at y
  have b : 5*n^2*(m*n) < n^4*m := by
    calc
      _ = 5*(n^3*m) := by ring
      _ < n*(n^3*m) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  unfold D at p; omega

def R (n : ℕ) := 20*n^2

lemma lower (n j : ℕ) (hn : 6 ≤ n) : (j+1)*n^3 ≤ 6*τ (R n) j := by
  let m := j/3
  let a := 2*(5*n^2)
  have z : a * gap a j ≤ τ (R n) j := by
    have aux (k : ℕ) : k * gap a j ≤ τ (a+k) j := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, tau_add (a+k)]
        exact Nat.add_le_add ih (gap_rank j (by omega))
    have e : R n = a+a := by unfold R a; ring
    rw [e]; exact aux a
  have l : (j+1)*n ≤ 6*gap a j := by
    by_cases h : 0 < m
    · have b := big_gap m n h hn
      have e : 3*m ≤ j := by unfold m; omega
      have f := gap_label a e
      have w := Nat.mul_le_mul_right n (show j+1 ≤ 6*m by unfold m; omega)
      rw [mul_assoc] at w
      change m*n ≤ gap a (3*m) at b
      omega
    · have b := gap_eq a j
      have e : j+1 ≤ 3 := by unfold m at h; omega
      have u : n ≤ a := by unfold a; nlinarith
      have f := Nat.mul_le_mul_right n e
      omega
  calc
    _ = n^2*((j+1)*n) := by ring
    _ ≤ n^2*(6*gap a j) := Nat.mul_le_mul_left _ l
    _ = 6*(n^2*gap a j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ (show n^2 ≤ a by unfold a; omega)) z)

lemma row (n t : ℕ) (hn : 6 ≤ n) : C (R n) t * n^3 ≤ 6*t := by
  cases e : C (R n) t with
  | zero => simp
  | succ j =>
    have a : τ (R n + 1) j ≤ t := time_read.mpr (by omega)
    rw [tau_add] at a
    have := lower n j hn
    omega

lemma row_mono {r s : ℕ} (h : r ≤ s) (t : ℕ) : C s t ≤ C r t := by
  by_contra! e
  have := (reads t _ s).mpr e
  have a := (reads t (C r t) r).mp (by omega)
  omega

lemma part_inc {a b : ℕ} (h : a ≤ b) (t : ℕ) : S b t ≤ S a t + (b-a)*C a t := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [ss, show b+1-a=b-a+1 by omega, Nat.succ_mul]
    have := row_mono hb t
    omega

lemma tail (t n : ℕ) (hn : 6 ≤ n) : n*(t-S (R n) t) ≤ 720*t := by
  suffices ∀ k i : ℕ, 6 ≤ i → t ≤ i+k → i*(t-S (R i) t) ≤ 720*t from
    this t n hn (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi h
    rw [full t _ (by unfold R; nlinarith), Nat.sub_self, mul_zero]
    omega
  | succ k ih =>
    intro i hi h
    specialize ih (i+1) (by omega) (by omega)
    have b := row i t hi
    have e : R (i+1) = R i + (40*i+20) := by unfold R; ring
    have f := part_inc (show R i ≤ R (i+1) by omega) t
    rw [show R (i+1) - R i = 40*i+20 by omega] at f
    have g : i*(i+1)*((40*i+20)*C (R i) t) ≤ 720*t := by
      calc
        _ = (i*(i+1)*(40*i+20))*C (R i) t := by ring
        _ ≤ (i*(2*i)*(60*i))*C (R i) t := by gcongr <;> omega
        _ = 120*(C (R i) t*i^3) := by ring
        _ ≤ _ := by omega
    have z : t-S (R i) t ≤ (t-S (R (i+1)) t) + (40*i+20)*C (R i) t := by omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos i)
    have u := Nat.mul_le_mul_left (i*(i+1)) z
    rw [mul_add] at u
    nlinarith only [u, g, Nat.mul_le_mul_left i ih]
