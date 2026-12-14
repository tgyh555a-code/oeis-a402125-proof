import Energy

open Filter Topology
namespace Age
noncomputable section

/-- Entry r corresponds to the (r+1)-st reading. -/
def profile (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x,x)
  | r+1 =>
    let (b,h) := profile x r
    (b*h, h+b*h)

def weight (x : ℝ) (r : ℕ) := (profile x r).1
def cumMass (x : ℝ) (r : ℕ) := (profile x r).2

@[simp] lemma weight_zero (x : ℝ) : weight x 0 = x := rfl
@[simp] lemma mass_zero (x : ℝ) : cumMass x 0 = x := rfl
lemma weight_step (x : ℝ) (r : ℕ) :
    weight x (r+1) = weight x r * cumMass x r := rfl
lemma mass_step (x : ℝ) (r : ℕ) :
    cumMass x (r+1) = cumMass x r + weight x (r+1) := rfl

lemma profile_cont (r : ℕ) :
    Continuous (fun x => weight x r) ∧ Continuous (fun x => cumMass x r) := by
  induction r with
  | zero => exact ⟨continuous_id, continuous_id⟩
  | succ r ih => exact ⟨ih.1.mul ih.2, ih.2.add (ih.1.mul ih.2)⟩

lemma profile_pos {x : ℝ} (hx : 0 < x) (r : ℕ) :
    0 < weight x r ∧ 0 < cumMass x r := by
  induction r with
  | zero => exact ⟨hx,hx⟩
  | succ r ih => exact ⟨mul_pos ih.1 ih.2, add_pos ih.2 (mul_pos ih.1 ih.2)⟩

lemma mass_mono {x : ℝ} (hx : 0 < x) : Monotone (cumMass x) :=
  monotone_nat_of_le_succ fun r => by
    rw [mass_step]
    exact le_add_of_nonneg_right (profile_pos hx _).1.le

def admissible := {x : ℝ | ∀ r, cumMass x r ≤ 1}
def lambda := sSup admissible

lemma admissible_bdd : BddAbove admissible :=
  ⟨1, fun _ h => h 0⟩

/-- Once the weighted remainder fits below q, all later iterates stay below q. -/
lemma trap {x B q : ℝ} {r : ℕ} (hx : 0 < x) (hb : 0 ≤ B)
    (hq : q ≤ 1) (hk : (1+B)*q ≤ B)
    (hr : cumMass x r + B*weight x r ≤ q) : x ∈ admissible := by
  have aux (n : ℕ) (hn : r ≤ n) : cumMass x n + B*weight x n ≤ q := by
    induction n, hn using Nat.le_induction with
    | base => exact hr
    | succ n _ ih =>
      have w := (profile_pos hx n).1.le
      have hl : cumMass x n ≤ q := le_trans (le_add_of_nonneg_right (mul_nonneg hb w)) ih
      have h := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1+B)).trans hk) w
      rw [mass_step, weight_step]
      linarith
  intro n
  have k := aux (max n r) (le_max_right _ _)
  exact (mass_mono hx (le_max_left n r)).trans
    ((le_add_of_nonneg_right (mul_nonneg hb (profile_pos hx (max n r)).1.le)).trans
      (k.trans hq))

lemma quarter_mem : (1:ℝ)/4 ∈ admissible :=
  trap (r:=0) (B:=1) (q:=1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma lambda_pos : 0 < lambda :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (le_csSup admissible_bdd quarter_mem)

lemma lambda_mem : lambda ∈ admissible := by
  have hc : IsClosed admissible := by
    rw [show admissible = ⋂ r, {x : ℝ | cumMass x r ≤ 1} by ext; simp [admissible]]
    exact isClosed_iInter fun r => isClosed_le (profile_cont r).2 continuous_const
  exact hc.csSup_mem ⟨_, quarter_mem⟩ admissible_bdd

def b := weight lambda
def H := cumMass lambda

lemma b_pos (r : ℕ) : 0 < b r := (profile_pos lambda_pos r).1
lemma H_pos (r : ℕ) : 0 < H r := (profile_pos lambda_pos r).2
lemma H_le (r : ℕ) : H r ≤ 1 := lambda_mem r
lemma b_next (r : ℕ) : b (r+1) = b r * H r := weight_step _ _
lemma H_next (r : ℕ) : H (r+1) = H r + b r * H r := rfl

lemma b_le (r : ℕ) : b r ≤ 1 := by
  cases r with
  | zero => exact H_le 0
  | succ r =>
    have h := H_le (r+1)
    change H r + b (r+1) ≤ 1 at h
    linarith [H_pos r]

theorem mass_limit : Tendsto H Filter.atTop (𝓝 1) := by
  have hB : BddAbove (Set.range H) := ⟨1, by rintro _ ⟨r,rfl⟩; exact H_le r⟩
  let l := ⨆ r, H r
  have hlim : Tendsto H Filter.atTop (𝓝 l) :=
    tendsto_atTop_ciSup (mass_mono lambda_pos) hB
  suffices l = 1 by rwa [this] at hlim
  have hl : l ≤ 1 := ciSup_le H_le
  by_contra h
  have lt := lt_of_le_of_ne hl h
  have hl0 : 0 < l := (H_pos 0).trans_le (le_ciSup hB 0)
  let q := (l+1)/2
  have ql : l < q := by unfold q; linarith
  have q1 : q < 1 := by unfold q; linarith
  let B := q/(1-q)
  have hpos : 0 < 1-q := by linarith
  have hb : 0 ≤ B := (div_pos (hl0.trans ql) hpos).le
  have hk : (1+B)*q ≤ B := by
    have e : B*(1-q) = q := div_mul_cancel₀ _ hpos.ne'
    linarith
  have hs : Tendsto (fun n => H (n+1)) Filter.atTop (𝓝 l) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun n => H (n+1) + B*b (n+1)) Filter.atTop (𝓝 l) := by
    have h' := hs.add ((hs.sub hlim).const_mul B)
    simp only [sub_self, mul_zero, add_zero] at h'
    apply h'.congr'
    exact Eventually.of_forall fun n => by
      change H (n+1) + B * (H (n+1) - H n) = H (n+1) + B*b (n+1)
      rw [H_next, b_next]; ring
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds ql)).exists
  have hc : Continuous (fun x => cumMass x (n+1) + B*weight x (n+1)) :=
    (profile_cont (n+1)).2.add (continuous_const.mul (profile_cont (n+1)).1)
  have he : ∀ᶠ x in 𝓝 lambda, cumMass x (n+1) + B*weight x (n+1) < q :=
    hc.continuousAt.eventually (gt_mem_nhds hn)
  obtain ⟨x,hx,hx'⟩ := ((frequently_gt_nhds lambda).and_eventually he).exists
  exact (not_le.mpr hx) (le_csSup admissible_bdd
    (trap (lambda_pos.trans hx) hb q1.le hk hx'.le))

lemma sum_b (r : ℕ) : ∑ i ∈ Finset.range (r+1), b i = H r := by
  induction r with
  | zero => simp [b,H]
  | succ r ih => rw [Finset.sum_range_succ, ih]; rfl

theorem b_hasSum : HasSum b 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => (b_pos i).le)]
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [sum_b] using mass_limit

/-- Somos recurrence with its conventional zero initial partial sum. -/
def somos (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => cumMass x r

theorem somos_step (x : ℝ) (r : ℕ) :
    somos x (r+2) = somos x (r+1) * (1 + somos x (r+1) - somos x r) := by
  cases r with
  | zero => simp [somos, mass_step, weight_step]; ring
  | succ r =>
    simp only [somos, mass_step x (r+1), weight_step x (r+1), mass_step x r]
    ring

lemma profile_compare {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    weight x n ≤ weight y n ∧ cumMass x n + (y-x) ≤ cumMass y n := by
  induction n with
  | zero => simp [hxy]
  | succ n ih =>
    have h : weight x (n+1) ≤ weight y (n+1) := by
      rw [weight_step, weight_step]
      exact mul_le_mul ih.1 (by linarith [ih.2]) (profile_pos hx n).2.le
        (profile_pos (hx.trans_le hxy) n).1.le
    refine ⟨h, ?_⟩
    rw [mass_step, mass_step]
    linarith [ih.2]

theorem somos_bounded_iff {x : ℝ} (hx : 0 < x) :
    BddAbove (Set.range (somos x)) ↔ x ≤ lambda := by
  constructor
  · rintro ⟨u,hu⟩
    have hb : BddAbove (Set.range (cumMass x)) := by
      refine ⟨u, ?_⟩
      rintro _ ⟨r,rfl⟩
      exact hu ⟨r+1,rfl⟩
    apply le_csSup admissible_bdd
    intro n
    by_contra! hn
    have hw (r : ℕ) (hr : n ≤ r) : weight x n ≤ weight x r := by
      induction r, hr using Nat.le_induction with
      | base => exact le_rfl
      | succ r hr ih =>
        rw [weight_step]
        exact ih.trans (le_mul_of_one_le_right (profile_pos hx r).1.le
          (hn.le.trans (mass_mono hx hr)))
    have ht := tendsto_atTop_ciSup (mass_mono hx) hb
    have hs : Tendsto (fun r => cumMass x (r+1)) Filter.atTop (𝓝 (⨆ r, cumMass x r)) :=
      ht.comp (tendsto_add_atTop_nat 1)
    have bad : weight x n ≤ (⨆ r, cumMass x r) - (⨆ r, cumMass x r) := by
      apply ge_of_tendsto (hs.sub ht)
      filter_upwards [eventually_ge_atTop n] with r hr
      simp only [mass_step, add_sub_cancel_left]
      exact hw (r+1) (by omega)
    rw [sub_self] at bad
    exact not_le.mpr (profile_pos hx n).1 bad
  · intro h
    refine ⟨1, ?_⟩
    rintro _ ⟨_|r,rfl⟩
    · exact zero_le_one
    · change cumMass x r ≤ 1
      have a := (profile_compare hx h r).2
      have c : cumMass lambda r ≤ 1 := H_le r
      linarith

theorem normalized_unique {x : ℝ} (hx : 0 < x)
    (ht : Tendsto (cumMass x) Filter.atTop (𝓝 1)) : x = lambda := by
  have compare {y z : ℝ} (hy : 0 < y) (h : y ≤ z)
      (ty : Tendsto (cumMass y) Filter.atTop (𝓝 1))
      (tz : Tendsto (cumMass z) Filter.atTop (𝓝 1)) : z ≤ y := by
    have := le_of_tendsto_of_tendsto' (ty.add_const (z-y)) tz
      (fun n => (profile_compare hy h n).2)
    linarith
  rcases le_total x lambda with h|h
  · exact le_antisymm h (compare hx h ht mass_limit)
  · exact le_antisymm (compare lambda_pos h mass_limit ht) h
