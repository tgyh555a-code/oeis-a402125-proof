import Profile

open Filter Topology
namespace Age
noncomputable section

@[simp] theorem somos_zero (x : ℝ) : somos x 0 = 0 := rfl
@[simp] theorem somos_one (x : ℝ) : somos x 1 = x := rfl

theorem somos_below {x : ℝ} (hx : 0 ≤ x) (h : x < lambda) :
    ∃ u < (1:ℝ), Tendsto (somos x) Filter.atTop (𝓝 u) := by
  rcases hx.eq_or_lt with e|e
  · subst x
    refine ⟨0,zero_lt_one,?_⟩
    have hz (r : ℕ) : cumMass 0 r = 0 := by
      induction r with
      | zero => rfl
      | succ r ih => rw [mass_step, weight_step, ih, mul_zero, add_zero]
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [somos, hz]
    exact tendsto_const_nhds
  have hl (n : ℕ) : cumMass x n ≤ 1 - (lambda - x) := by
    rw [le_sub_iff_add_le]
    exact (profile_compare e h.le n).2.trans (H_le n)
  have hb : BddAbove (Set.range (cumMass x)) :=
    ⟨_, by rintro _ ⟨r,rfl⟩; exact hl r⟩
  refine ⟨⨆ n, cumMass x n, (ciSup_le hl).trans_lt (by linarith), ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_atTop_ciSup (mass_mono e) hb

theorem somos_critical : Tendsto (somos lambda) Filter.atTop (𝓝 1) :=
  (tendsto_add_atTop_iff_nat 1).mp mass_limit

theorem somos_above {x : ℝ} (h : lambda < x) :
    Tendsto (somos x) Filter.atTop Filter.atTop := by
  have hx := lambda_pos.trans h
  have hu : ¬ BddAbove (Set.range (somos x)) :=
    (somos_bounded_iff hx).not.mpr (not_le.mpr h)
  have hm : Monotone (somos x) := by
    apply monotone_nat_of_le_succ
    rintro (_|n)
    · exact hx.le
    · exact mass_mono hx (Nat.le_succ n)
  apply tendsto_atTop.mpr
  intro y
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := not_bddAbove_iff.mp hu y
  filter_upwards [eventually_ge_atTop n] with m hnm
  exact hn.le.trans (hm hnm)

theorem somos_unique {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (somos x) Filter.atTop (𝓝 1) ↔ x = lambda := by
  refine ⟨fun ht => ?_, fun e => e.symm ▸ somos_critical⟩
  rcases hx.eq_or_lt with e|e
  · obtain ⟨u,hu,ht'⟩ := somos_below hx (e ▸ lambda_pos)
    exact (hu.ne (tendsto_nhds_unique ht' ht)).elim
  exact normalized_unique e ((tendsto_add_atTop_iff_nat 1).mpr ht)
