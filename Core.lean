import Std

/- Finite parts of the A402125 proof. Visits are indexed from 1.
   A clock is the array of reading times for one label, including time 0. -/
namespace Deck
set_option maxHeartbeats 1000000

def partialSum (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => partialSum x n + x (n+1)

theorem window (v : Nat → Nat) (a b u w G : Nat)
    (hab : a ≤ b) (ha : v a ≤ u) (hb : w < v (b+1))
    (gap : ∀ k, a ≤ k → k ≤ b → v (k+1) ≤ v k + G) :
    w ≤ u + (b-a+1)*G := by
  have aux (n : Nat) (hn : n ≤ b-a+1) : v (a+n) ≤ u + n*G := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      have h := gap (a+n) (by omega) (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have q := ih (by omega)
      omega
  have h := aux (b-a+1) (by omega)
  rw [show a + (b-a+1) = b+1 by omega] at h
  omega

theorem sumWindow (D G m : Nat) (gain : Nat → Nat)
    (h : ∀ k, 1 ≤ k → k ≤ m → D ≤ (gain k+1)*G) :
    m*D ≤ (m+partialSum gain m)*G := by
  induction m with
  | zero => simp
  | succ m ih =>
    have A := ih (by intros; apply h <;> omega)
    have B := h (m+1) (by omega) (by omega)
    rw [partialSum]
    grind

/-- The comparison uses the m labels in (2m,3m]. The last label
    contributes q_i(v)-s because q_i(u)=s. -/
theorem spread (m G u v prev : Nat) (clock : Nat → Nat → Nat)
    (a b : Nat → Nat) (huv : u ≤ v)
    (counts : ∀ k, 1 ≤ k → k ≤ m → a k ≤ b k ∧
      clock k (a k) ≤ u ∧ v < clock k (b k+1))
    (gaps : ∀ k, 1 ≤ k → k ≤ m → ∀ l, a k ≤ l → l ≤ b k →
      clock k (l+1) ≤ clock k l + G)
    (rank : prev + m + partialSum (fun k => b k - a k) m ≤ v-u) :
    (G+m)*prev ≤ G*(v-u) := by
  have h := sumWindow (v-u) G m (fun k => b k - a k) (by
    intro k lo hi
    obtain ⟨ab,ha,hb⟩ := counts k lo hi
    have hw := window (clock k) (a k) (b k) u v G ab ha hb (gaps k lo hi)
    omega)
  have le : m*(v-u) ≤ (v-u-prev)*G := by
    exact Nat.le_trans h (Nat.mul_le_mul_right G (by omega))
  have A := Nat.mul_le_mul_left m (show prev ≤ v-u by omega)
  have B : (v-u-prev)*G + prev*G = (v-u)*G := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  grind

theorem growth (D : Nat → Nat) (G m k : Nat)
    (base : m ≤ D 1) (step : ∀ s, 1 ≤ s → s ≤ k → (G+m)*D s ≤ G*D (s+1))
    (cap : D (k+1) ≤ (k+1)*G) :
    m*(G+m)^k ≤ (k+1)*G^(k+1) := by
  have aux (l : Nat) (hl : l ≤ k) : m*(G+m)^l ≤ D (l+1)*G^l := by
    induction l with
    | zero => simpa using base
    | succ l ih =>
      have A := Nat.mul_le_mul_right (G+m) (ih (by omega))
      have B := Nat.mul_le_mul_right (G^l) (step (l+1) (by omega) hl)
      rw [Nat.pow_succ, Nat.pow_succ]
      grind
  have B := Nat.mul_le_mul_right (G^k) cap
  rw [Nat.pow_succ]
  have A := aux k (by omega)
  grind

/-- This cancellation is order-theoretic. The hypotheses on the
    integrals come from convexity and change of variables in the paper. -/
theorem cancel (I J D : Nat → Int) (n : Nat)
    (base : I 0 = J 0)
    (step : ∀ r, r < n → I (r+1) + J r + D r ≤ I r + J (r+1))
    (hpos : ∀ r, 0 ≤ D r) (k : Nat) (hk : k < n) :
    I n + D k ≤ J n := by
  have before (r : Nat) (hr : r ≤ n) : I r ≤ J r := by
    induction r with
    | zero => omega
    | succ r ih =>
      have A := step r hr
      have B := hpos r
      have C := ih (by omega)
      omega
  have after (r : Nat) (hr : k < r) (h : r ≤ n) : I r + D k ≤ J r := by
    induction r with
    | zero => omega
    | succ r ih =>
      have A := step r h
      have B := hpos r
      by_cases e : k = r
      · have C := before r (by omega)
        subst r
        omega
      · have C := ih (by omega) (by omega)
        omega
  exact after n hk (by omega)

#print axioms window
#print axioms sumWindow
#print axioms spread
#print axioms growth
#print axioms cancel
end Deck
