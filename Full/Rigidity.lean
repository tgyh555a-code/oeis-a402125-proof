import Profile

open Filter Topology Real
namespace Age
noncomputable section

/-- A scaled limit of the individual counts and their partial sums. -/
structure Curves (c p : ℕ → ℝ → ℝ) : Prop where
  cf : ∀ r, Flow (c r)
  pf : ∀ r, Flow (p r)
  orig : ∀ r, p r 0 = 0
  base : p 0 = c 0
  step : ∀ r t, p (r+1) t = p r t + c (r+1) t
  comp : ∀ r t, c (r+1) t = c r (p r t)
  total : Tendsto (fun r => p r 1) Filter.atTop (𝓝 1)

namespace Curves
variable {c p : ℕ → ℝ → ℝ} (h : Curves c p)
include h

lemma unit (r : ℕ) : 0 ≤ p r 1 ∧ p r 1 ≤ 1 := by
  simpa only [h.orig, sub_zero] using h.pf r 0 1 zero_le_one

lemma dg (r : ℕ) : Good (dev (p r) (p (r+1)) (b r)) := by
  apply devGood (h.pf r) (h.pf _) (h.cf (r+1)) (b_pos r) (b_le r) (h.step r)
  intro u v huv
  rw [h.comp, h.comp]
  exact (h.cf r _ _ (fm (h.pf r) huv)).2

omit h in
def excess (c p : ℕ → ℝ → ℝ) (r : ℕ) : ℝ :=
  act (E (p r) (H r)) 0 1 - act (E (c r) (b r)) 0 1

lemma step_bound (r : ℕ) :
    excess c p r + act (dev (p r) (p (r+1)) (b r)) 0 1 ≤ excess c p (r+1) := by
  have w := good (h.cf r) (b_pos r) (b_le r)
  obtain ⟨hl, hr⟩ := h.unit r
  have k := super_act w 0 (p r 1) 1 hl hr
  have u := act_nonneg w hr
  have a := transfer (h.pf r) (h.cf r) (h.pf _) (h.cf _)
    (b_pos r) (b_le r) (H_pos r) (H_le (r+1)) (h.comp r) (h.step r) 0 1 zero_le_one
  rw [h.orig] at a
  unfold excess
  rw [H_next, b_next]
  linarith

lemma increasing : Monotone (excess c p) := by
  apply monotone_nat_of_le_succ
  intro r
  exact (le_add_of_nonneg_right (act_nonneg (h.dg r) zero_le_one)).trans (h.step_bound r)

lemma excess_zero (r : ℕ) : excess c p r = 0 := by
  have init : excess c p 0 = 0 := by
    unfold excess
    rw [h.base, show H 0 = b 0 from rfl, sub_self]
  refine le_antisymm ?_ (init ▸ h.increasing (Nat.zero_le r))
  have hi : Tendsto (fun n => 1 - p n 1 - log (H n)) Filter.atTop (𝓝 0) := by
    simpa using ((h.total.const_sub 1).sub (mass_limit.log one_ne_zero))
  apply ge_of_tendsto hi
  filter_upwards [eventually_ge_atTop r] with n hn
  apply (h.increasing hn).trans
  have upper := act_upper (h.pf n) (H_pos n) (H_le n) (a:=0) (b:=1) zero_le_one
  rw [h.orig, sub_zero, sub_zero, mul_one] at upper
  exact (sub_le_self _ (act_nonneg (good (h.cf n) (b_pos n) (b_le n))
    zero_le_one)).trans upper

lemma factor (r : ℕ) : p (r+1) 1 = (1+b r)*p r 1 := by
  have d := (earn_le (h.dg r) (Earn.one (a:=0) (b:=1) zero_le_one))
  have s := h.step_bound r
  rw [h.excess_zero, h.excess_zero, zero_add] at s
  have bound := d.trans s
  rw [dev, h.orig, h.orig, sub_zero, sub_zero] at bound
  have hl := (h.unit r).1
  have hb : 0 < 1+b r := add_pos one_pos (b_pos r)
  by_contra he
  apply not_lt.mpr bound
  apply Lpos (h.unit _).1 (mul_nonneg hb.le hl) _ he
  rcases hl.eq_or_lt with hp|hp
  · left
    have h0 : c r 0 = 0 := by
      cases r with
      | zero => rw [← h.base, h.orig]
      | succ r =>
        have a := h.step r 0
        rw [h.orig, h.orig, zero_add] at a
        exact a.symm
    rw [h.step, h.comp, ← hp, h0, add_zero]
  · exact Or.inr (mul_pos hb hp)

lemma proportional (r : ℕ) : p r 1 * lambda = H r * p 0 1 := by
  induction r with
  | zero => change p 0 1 * lambda = lambda * p 0 1; ring
  | succ r ih =>
    rw [h.factor, H_next, mul_assoc, ih]
    ring

lemma initial : p 0 1 = lambda := by
  have hl : Tendsto (fun r => H r * p 0 1) Filter.atTop (𝓝 (1 * lambda)) :=
    (h.total.mul_const lambda).congr' (Eventually.of_forall h.proportional)
  simpa using (tendsto_nhds_unique (mass_limit.mul_const (p 0 1)) hl)

lemma partial_mass (r : ℕ) : p r 1 = H r := by
  apply mul_right_cancel₀ lambda_pos.ne'
  rw [h.proportional, h.initial]

theorem identify (r : ℕ) : c r 1 = b r := by
  cases r with
  | zero => rw [← h.base, h.initial]; rfl
  | succ r =>
    have eq := h.step r 1
    rw [h.partial_mass, h.partial_mass, H_next] at eq
    rw [b_next]
    exact (add_left_cancel eq).symm
