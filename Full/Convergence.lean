import Scaling

open Filter Topology
namespace Age
noncomputable section

/-- Number of distinct one-based labels observed in the first t draws. -/
def K (t : ℕ) := ((Finset.range t).image (fun n => card n + 1)).card

lemma seen (i t : ℕ) : i ∈ (Finset.range t).image card ↔ 0 < q t i := by
  induction t with
  | zero => simp [q,pile]
  | succ t ih =>
    rw [Finset.range_add_one, Finset.image_insert, Finset.mem_insert, ih, qstep]
    by_cases h : i = card t <;> simp [h]

lemma labels_seen (t : ℕ) : (Finset.range t).image card = Finset.range (C 0 t) := by
  ext i
  rw [seen, reads, Finset.mem_range]

theorem distinct_eq (t : ℕ) : K t = C 0 t := by
  have h : (Finset.range t).image (fun n => card n + 1) =
      (Finset.range (C 0 t)).image Nat.succ := by
    rw [← labels_seen, Finset.image_image]
    rfl
  rw [K,h,Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]

theorem A402125 : Tendsto (fun t => (K t : ℝ) / t) Filter.atTop (𝓝 lambda) := by
  simp only [distinct_eq]
  exact frequency_limit 0

theorem reading_time_limit (r : ℕ) :
    Tendsto (fun j : ℕ => ((j:ℝ)+1) / τ (r+1) j) Filter.atTop (𝓝 (b r)) := by
  have ht : Tendsto (τ (r+1)) Filter.atTop Filter.atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    exact le_trans (time_read.mp (le_refl (τ (r+1) j))).le (cle _ _)
  apply ((frequency_limit r).comp ht).congr'
  refine Eventually.of_forall fun j => ?_
  have eq : C r (τ (r+1) j) = j+1 := by
    obtain ⟨t,e,hc,hr⟩ := event r j
    have hl := label t
    rw [hr,hc] at hl
    rw [e,C,if_pos hr,← hl]
  simp only [Function.comp_apply, eq, Nat.cast_add, Nat.cast_one]

lemma empirical_sum (t : ℕ) (ht : 0 < t) :
    HasSum (fun r => (C r t : ℝ) / t) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun r => frac_nn t (C r t)) 1).mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t] with n hn
  have h : ∑ r ∈ Finset.range n, (C r t : ℝ) = (t:ℝ) := by
    exact_mod_cast (show ∑ r ∈ Finset.range n, C r t = t from full t n hn)
  change (1:ℝ) = ∑ r ∈ Finset.range n, (C r t : ℝ) / t
  simp only [div_eq_mul_inv, ← Finset.sum_mul, h]
  exact (mul_inv_cancel₀ (by positivity : (t:ℝ) ≠ 0)).symm

def overlap (t r : ℕ) := min ((C r t : ℝ) / t) (b r)

lemma overlap_nn (t r : ℕ) : 0 ≤ overlap t r :=
  le_min (frac_nn t (C r t)) (b_pos r).le

lemma overlap_sum (t : ℕ) : Summable (overlap t) :=
  b_hasSum.summable.of_nonneg_of_le (overlap_nn t) (fun _ => min_le_right _ _)

lemma overlap_limit : Tendsto (fun t => ∑' r, overlap t r) Filter.atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨n,hn⟩ := (mass_limit.eventually (lt_mem_nhds hz)).exists
    have h : Tendsto (fun t => ∑ r ∈ Finset.range (n+1), overlap t r)
        Filter.atTop (𝓝 (H n)) := by
      rw [← sum_b]
      apply tendsto_finset_sum
      intro i _
      simpa only [min_self] using (frequency_limit i).min
        (tendsto_const_nhds (x:=b i))
    filter_upwards [h.eventually (lt_mem_nhds hn)] with t ht
    exact ht.trans_le ((overlap_sum t).sum_le_tsum _ (fun i _ => overlap_nn t i))
  · intro z hz
    refine Eventually.of_forall fun t => ?_
    have hl := (overlap_sum t).tsum_le_tsum (fun i => min_le_right _ (b i)) b_hasSum.summable
    exact hl.trans_lt (b_hasSum.tsum_eq.symm ▸ hz)

theorem error_sum (t : ℕ) (ht : 0 < t) :
    HasSum (fun r => |(C r t : ℝ) / t - b r|) (1+1-2*(∑' r, overlap t r)) := by
  apply (((empirical_sum t ht).add b_hasSum).sub ((overlap_sum t).hasSum.mul_left 2)).congr_fun
  intro r
  unfold overlap
  rcases le_total ((C r t : ℝ) / t) (b r) with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Convergence in ℓ¹ of the entire reading-rank distribution for the original deck. -/
theorem distribution_limit :
    Tendsto (fun t => ∑' r, |(C r t : ℝ) / t - b r|) Filter.atTop (𝓝 0) := by
  have h := (overlap_limit.const_mul 2).const_sub (1+1)
  rw [show (1:ℝ)+1-2*1=0 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (error_sum t ht).tsum_eq.symm
