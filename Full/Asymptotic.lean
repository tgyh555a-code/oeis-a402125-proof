import Profile

open Filter Topology
namespace Age
noncomputable section

def rest (n : ℕ) := 1 - H n

lemma rest_pos (n : ℕ) : 0 < rest n := by
  have h := H_le (n+1)
  rw [H_next] at h
  unfold rest
  linarith [mul_pos (b_pos n) (H_pos n)]

lemma rest_limit : Tendsto rest Filter.atTop (𝓝 0) := by
  simpa only [sub_self] using mass_limit.const_sub 1

lemma rest_next (n : ℕ) : rest (n+1) = rest n - b (n+1) := by
  unfold rest
  rw [H_next, b_next]; ring

lemma b_decr : Antitone b := by
  apply antitone_nat_of_succ_le
  intro n
  rw [b_next]
  exact mul_le_of_le_one_right (b_pos n).le (H_le n)

/-- The difference between successive remainders in this identity is a square. -/
def residual (n : ℕ) := rest n ^ 2 - 2 * b (n+1)

lemma residual_step (n : ℕ) : residual n - residual (n+1) = b (n+1)^2 := by
  unfold residual
  rw [b_next (n+1), rest_next n, H_next, b_next]
  unfold rest
  ring

lemma residual_limit : Tendsto residual Filter.atTop (𝓝 0) := by
  have h : Tendsto (fun n => rest (n+1)) Filter.atTop (𝓝 0) :=
    rest_limit.comp (tendsto_add_atTop_nat 1)
  have k := (rest_limit.pow 2).sub ((rest_limit.sub h).const_mul 2)
  norm_num at k
  apply k.congr'
  refine Eventually.of_forall fun n => ?_
  change rest n ^ 2 - 2 * (rest n - rest (n+1)) = residual n
  rw [rest_next, sub_sub_cancel]
  rfl

lemma residual_bounds (n : ℕ) :
    0 ≤ residual n ∧ residual n ≤ b (n+1) * rest n := by
  constructor
  · have hm : Antitone residual := antitone_nat_of_succ_le fun i =>
      sub_nonneg.mp ((residual_step i).symm ▸ sq_nonneg (b (i+1)))
    exact le_of_tendsto residual_limit
      ((eventually_ge_atTop n).mono fun _ hn => hm hn)
  · have ht := residual_limit.sub (rest_limit.const_mul (b (n+1)))
    rw [mul_zero, sub_zero] at ht
    apply sub_nonpos.mp
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop n] with m hm
    change residual n - b (n+1)*rest n ≤ residual m - b (n+1)*rest m
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have k := mul_le_mul_of_nonneg_right (b_decr (Nat.succ_le_succ hm)) (b_pos (m+1)).le
      rw [rest_next]
      linarith [residual_step m]

lemma quadratic_limit :
    Tendsto (fun n => b (n+1) / rest n ^ 2) Filter.atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun n => 1 / (2 + rest n)) Filter.atTop (𝓝 (1/2)) := by
    simpa only [add_zero, Pi.div_apply] using (tendsto_const_nhds (x:=(1:ℝ))).div (rest_limit.const_add 2) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · intro n
    have k := (residual_bounds n).2
    have hp := rest_pos n
    unfold residual at k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · intro n
    have k := (residual_bounds n).1
    have hp := rest_pos n
    unfold residual at k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

lemma inverse_step_limit :
    Tendsto (fun n => (rest (n+1))⁻¹ - (rest n)⁻¹) Filter.atTop (𝓝 (1/2)) := by
  have k := quadratic_limit.div ((quadratic_limit.mul rest_limit).const_sub 1) (by norm_num)
  rw [mul_zero, sub_zero, div_one] at k
  apply k.congr'
  refine Eventually.of_forall fun n => ?_
  have a := (rest_pos n).ne'
  have d := (rest_pos (n+1)).ne'
  have e : 1 - b (n+1) / rest n ^ 2 * rest n = rest (n+1) / rest n := by
    rw [rest_next]
    field_simp
    ring
  simp only [Pi.div_apply]
  rw [e]
  field_simp
  rw [rest_next]
  ring

private lemma lower_slope {u : ℕ → ℝ} {l z : ℝ}
    (h : Tendsto (fun n => u (n+1) - u n) Filter.atTop (𝓝 l)) (hz : z < l) :
    ∀ᶠ n : ℕ in Filter.atTop, z < u n / n := by
  obtain ⟨a, hza, hal⟩ := exists_between hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hal))
  let c := u N - a*N
  have aux (n : ℕ) (hn : N ≤ n) : a*n+c ≤ u n := by
    induction n, hn using Nat.le_induction with
    | base => unfold c; linarith
    | succ n hn ih =>
      push_cast
      have k : a < u (n+1) - u n := hN n hn
      linarith
  have ht := (tendsto_const_div_atTop_nhds_zero_nat c).const_add a
  rw [add_zero] at ht
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
    ht.eventually (lt_mem_nhds hza)] with n hn hp he
  apply he.trans_le
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hp
  rw [le_div_iff₀ hnp, add_mul, div_mul_cancel₀ _ hnp.ne']
  exact aux n hn

lemma rest_asymptotic :
    Tendsto (fun n : ℕ => ((n:ℝ) + 1) * rest n) Filter.atTop (𝓝 2) := by
  have h : Tendsto (fun n : ℕ => (rest n)⁻¹ / n) Filter.atTop (𝓝 (1/2)) := by
    apply tendsto_order.mpr
    refine ⟨fun _ hz => lower_slope (u:=fun n => (rest n)⁻¹) inverse_step_limit hz, ?_⟩
    intro z hz
    have hn : Tendsto (fun n => -(rest (n+1))⁻¹ - -(rest n)⁻¹)
        Filter.atTop (𝓝 (-(1/2))) := by
      simpa only [neg_sub_neg, neg_sub] using inverse_step_limit.neg
    have k := lower_slope (u:=fun n => -(rest n)⁻¹) hn (neg_lt_neg hz)
    simpa only [neg_div, neg_lt_neg_iff] using k
  have ht := (h.inv₀ (by norm_num)).add rest_limit
  norm_num at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [inv_div, div_inv_eq_mul, add_mul, one_mul]

theorem weight_asymptotic :
    Tendsto (fun n : ℕ => ((n:ℝ) + 1)^2 * b n) Filter.atTop (𝓝 2) := by
  have ht := ((rest_asymptotic.pow 2).mul quadratic_limit).div mass_limit one_ne_zero
  norm_num at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  have hp := (rest_pos n).ne'
  have hh := (H_pos n).ne'
  simp only [Pi.div_apply]
  rw [b_next]
  field_simp
  ring
