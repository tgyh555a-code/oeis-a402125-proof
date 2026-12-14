import Tail
import Rigidity

open Filter Topology
namespace Age
noncomputable section

def tick (t : ℕ) (x : ℝ) := ⌊(t:ℝ) * max x 0⌋₊
def frac (t a : ℕ) : ℝ := (a : ℝ) / t

@[simp] lemma tick_one (t : ℕ) : tick t 1 = t := by simp [tick]
@[simp] lemma tick_zero (t : ℕ) : tick t 0 = 0 := by simp [tick]
@[simp] lemma frac_zero (t : ℕ) : frac t 0 = 0 := by simp [frac]
lemma frac_mono (t : ℕ) : Monotone (frac t) := by
  intro a b h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

lemma frac_nn (t a : ℕ) : 0 ≤ frac t a := by unfold frac; positivity
lemma frac_add (t a b : ℕ) : frac t (a+b) = frac t a + frac t b := by
  simp [frac, add_div]

lemma tick_mono (t : ℕ) : Monotone (tick t) :=
  fun _ _ h => Nat.floor_mono
    (mul_le_mul_of_nonneg_left (max_le_max h le_rfl) (Nat.cast_nonneg _))

lemma tick_le (t : ℕ) (x : ℝ) : frac t (tick t x) ≤ max x 0 := by
  rcases (Nat.zero_le t).eq_or_lt with e|e
  · subst t; simp [frac]
  have ht : 0 < (t:ℝ) := by exact_mod_cast e
  rw [frac, div_le_iff₀ ht, mul_comm]
  exact Nat.floor_le (mul_nonneg ht.le (le_max_right x 0))

lemma tick_limit (x : ℝ) :
    Tendsto (fun t => frac t (tick t x)) Filter.atTop (𝓝 (max x 0)) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat 1).const_sub (max x 0)
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds _
    (Eventually.of_forall fun t => tick_le t x)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have a : 0 < (t:ℝ) := by exact_mod_cast ht
  change max x 0 - 1/(t:ℝ) ≤ (tick t x : ℝ)/t
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ a, mul_comm]
  exact (Nat.lt_floor_add_one _).le

def Scales (F : Filter ℕ) (f : ℕ → ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ x, Tendsto (fun t => frac t (f (tick t x))) F (𝓝 (g x))

lemma extract (U : Ultrafilter ℕ) (f : ℕ → ℕ) (hf : ∀ t, f t ≤ t) :
    ∃ g, Scales U f g := by
  have aux (x : ℝ) : ∃ y, Tendsto (fun t => frac t (f (tick t x))) (U : Filter ℕ) (𝓝 y) := by
    let v := fun t => frac t (f (tick t x))
    have hm : Set.Icc 0 (max x 0) ∈ U.map v := by
      apply Ultrafilter.mem_map.mpr
      exact Filter.Eventually.of_forall (f:= (U : Filter ℕ)) fun t =>
        show v t ∈ Set.Icc 0 (max x 0) from
          ⟨frac_nn _ _, (frac_mono t (hf _)).trans (tick_le t x)⟩
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map v) hm
    exact ⟨y,hy⟩
  exact Classical.axiomOfChoice aux

namespace Scales
variable {F : Filter ℕ} [F.NeBot] {f : ℕ → ℕ} {g : ℝ → ℝ}

lemma nn (h : Scales F f g) (x : ℝ) : 0 ≤ g x :=
  ge_of_tendsto' (h x) fun _ => frac_nn _ _

lemma origin (h : Scales F f g) (hz : f 0 = 0) : g 0 = 0 := by
  have ht := h 0
  simp only [tick_zero, hz, frac_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma flow (h : Scales F f g) (hF : F ≤ Filter.atTop) (hm : Monotone f)
    (hl : ∀ {u v}, u ≤ v → f v + u ≤ f u + v) : Flow g := by
  intro x y hxy
  constructor
  · exact sub_nonneg.mpr (le_of_tendsto_of_tendsto' (h x) (h y)
      fun t => frac_mono t (hm (tick_mono t hxy)))
  · have hh := le_of_tendsto_of_tendsto' ((h y).add ((tick_limit x).mono_left hF))
      ((h x).add ((tick_limit y).mono_left hF)) (fun t => by
        simp only [← frac_add]
        exact frac_mono t (hl (tick_mono t hxy)))
    rcases le_total x 0 with hx|hx
    · rw [max_eq_right hx] at hh
      rcases le_total y 0 with hy|hy
      · rw [max_eq_right hy] at hh; linarith
      · rw [max_eq_left hy] at hh; linarith
    · rw [max_eq_left hx, max_eq_left (hx.trans hxy)] at hh; linarith

omit [F.NeBot] in
lemma moving (h : Scales F f g) (hF : F ≤ Filter.atTop) (hm : Monotone f)
    (hl : ∀ {u v}, u ≤ v → f v + u ≤ f u + v)
    {a : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x)
    (ha : Tendsto (fun t => frac t (a t)) F (𝓝 x)) :
    Tendsto (fun t => frac t (f (a t))) F (𝓝 (g x)) := by
  have k (t u v : ℕ) :
      frac t (f u) ≤ frac t (f v) + |frac t u - frac t v| := by
    rcases le_total u v with huv|huv
    · exact (frac_mono t (hm huv)).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hk := frac_mono t (hl huv)
    rw [frac_add, frac_add] at hk
    linarith [le_abs_self (frac t u - frac t v)]
  have hb := (tick_limit x).mono_left hF
  rw [max_eq_left hx] at hb
  have low := (h x).sub (hb.sub ha).abs
  have high := (h x).add (ha.sub hb).abs
  rw [sub_self, abs_zero, sub_zero] at low
  rw [sub_self, abs_zero, add_zero] at high
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low high
    (fun t => sub_le_iff_le_add.mpr (k t (tick t x) (a t))) (fun t => k t _ _)

end Scales

variable {F : Filter ℕ} {c p : ℕ → ℝ → ℝ}

lemma rank_mono (t : ℕ) : Monotone (fun r => S r t) :=
  monotone_nat_of_le_succ fun r => by
    change S r t ≤ S (r+1) t
    rw [ss]
    exact Nat.le_add_right _ _

lemma total_scaled [F.NeBot] (hF : F ≤ Filter.atTop)
    (hp : ∀ r, Scales F (S (r+1)) (p r)) :
    Tendsto (fun r => p r 1) Filter.atTop (𝓝 1) := by
  have tp (r : ℕ) : Tendsto (fun t => frac t (S (r+1) t)) F (𝓝 (p r 1)) := by
    simpa only [tick_one] using hp r 1
  have tt : Tendsto (fun t => frac t t) F (𝓝 1) := by
    simpa only [tick_one, max_eq_left zero_le_one] using (tick_limit 1).mono_left hF
  have hm : Monotone (fun r => p r 1) := by
    intro r s h
    exact le_of_tendsto_of_tendsto' (tp r) (tp s)
      (fun t => frac_mono t (rank_mono t (Nat.succ_le_succ h)))
  have hu (r : ℕ) : p r 1 ≤ 1 :=
    le_of_tendsto_of_tendsto' (tp r) tt fun t => frac_mono t (sle _ _)
  have hb : BddAbove (Set.range (fun r => p r 1)) :=
    ⟨1, by rintro _ ⟨r,rfl⟩; exact hu r⟩
  have ht := tendsto_atTop_ciSup hm hb
  let l := ⨆ r, p r 1
  change Tendsto (fun r => p r 1) Filter.atTop (𝓝 l) at ht
  suffices l = 1 by rwa [this] at ht
  have hl : l ≤ 1 := ciSup_le hu
  apply le_antisymm hl
  by_contra! h
  have he := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (max (5:ℝ) (720/(1-l)))
  have hn' : 6 ≤ n := by
    have : 5 < (n : ℝ) := (le_max_left _ _).trans_lt hn
    exact_mod_cast this
  have htail : (n:ℝ) * (1 - p (R n) 1) ≤ 720*1 := by
    apply le_of_tendsto_of_tendsto' ((tt.sub (tp (R n))).const_mul (n:ℝ)) (tt.const_mul 720)
    intro t
    have hle : n*t ≤ 720*t + n*S (R n + 1) t := by
      have a := tail t n hn'
      have m : S (R n) t ≤ S (R n + 1) t := rank_mono t (Nat.le_succ _)
      have a' := Nat.mul_le_mul_left n m
      rw [Nat.mul_sub] at a
      omega
    have k := frac_mono t hle
    simp only [frac, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, add_div, mul_div_assoc] at k
    unfold frac
    linarith
  have low := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hn)
  have k : p (R n) 1 ≤ l := le_ciSup hb (R n)
  linarith [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

lemma scale_curves [F.NeBot] (hF : F ≤ Filter.atTop)
    (hc : ∀ r, Scales F (C r) (c r)) (hp : ∀ r, Scales F (S (r+1)) (p r)) :
    Curves c p := by
  refine ⟨fun r => (hc r).flow hF (cm r) (cl r),
    fun r => (hp r).flow hF (sm _) (sl _),
    fun r => (hp r).origin (sz _), ?_, ?_, ?_, total_scaled hF hp⟩
  · funext x
    have ht := hp 0 x
    simp only [S, Finset.sum_range_one] at ht
    exact tendsto_nhds_unique ht (hc 0 x)
  · intro r x
    have ht := hp (r+1) x
    simp only [ss (r+1), frac_add] at ht
    exact tendsto_nhds_unique ht ((hp r x).add (hc (r+1) x))
  · intro r x
    have hm := (hc r).moving hF (cm r) (cl r) ((hp r).nn x) (hp r x)
    have err : Tendsto (fun t => frac t (r+2)) F (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ((r+2 : ℕ) : ℝ)).mono_left hF
    have hu := (hc (r+1) x).add err
    rw [add_zero] at hu
    apply tendsto_nhds_unique _ hm
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hc (r+1) x) hu
    · exact fun t => frac_mono t (compose r _).1
    · intro t
      simp only [← frac_add]
      exact frac_mono t (compose r _).2

theorem frequency_limit (r : ℕ) :
    Tendsto (fun t => (C r t : ℝ) / t) Filter.atTop (𝓝 (b r)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice (fun i => extract U (C i) (cle i))
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice (fun i => extract U (S (i+1)) (sle (i+1)))
  rw [← (scale_curves hU hc hp).identify r]
  simpa only [tick_one, frac] using hc r 1
