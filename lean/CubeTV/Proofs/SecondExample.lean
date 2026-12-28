-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.Foundations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.SecondExample

private lemma oblique_2d_calc (a w : ℝ) (ha0 : 0 < a) (hw1 : 1 / 2 < w) (hw2 : w < 1)
    (hwa : w * (1 - w) = a) :
    let α : ℝ := a / w ^ 2
    let c : ℝ := 1 - α * (2 * w - 1)
    let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 ∧ |p.1 + α * p.2| ≤ c}
    volume.real S = 4 * (1 - a) ∧
    (∫ p in S, (3 * p.1 ^ 2 - 1) + (3 * p.2 ^ 2 - 1)) = -4 * (2 * a - 4 * a ^ 2) := by
  intro α c S
  have hw0 : 0 < w := by linarith
  have hα_eq : α = (1 - w) / w := by
    dsimp only [α]; rw [← hwa]; field_simp [hw0.ne']
  have hα_pos : 0 < α := by rw [hα_eq]; exact div_pos (by linarith) hw0
  have h2αw : 2 * α * w = 2 * (1 - w) := by rw [hα_eq]; field_simp [hw0.ne']
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1} := isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} := isClosed_Icc.preimage continuous_snd
    have h3 : IsClosed {p : ℝ × ℝ | |p.1 + α * p.2| ≤ c} :=
      isClosed_le ((continuous_fst.add (continuous_const.mul continuous_snd)).abs) continuous_const
    exact h1.inter (h2.inter h3)
  have hS_compact : IsCompact S := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      hS_closed ?_
    rintro ⟨x, y⟩ ⟨hx, hy, _⟩; exact ⟨hx, hy⟩
  have hSm : MeasurableSet S := hS_closed.measurableSet
  -- For fixed y ∈ [-1, 1], x lies in [max (-1) (-c - α y), min 1 (c - α y)]
  -- Note c - α y = 1 - h(y) and -c - α y = -1 + h(-y) where h(y) = α (y + 2w - 1).
  let H : ℝ → ℝ := fun y => max (α * (y + 2 * w - 1)) 0
  have hH_nonneg : ∀ y, 0 ≤ H y := fun y => le_max_right _ _
  have hH_lt_one : ∀ y ∈ Icc (-1 : ℝ) 1, H y < 1 := by
    intro y hy
    simp only [H, max_lt_iff]
    refine ⟨?_, zero_lt_one⟩
    have : α * (y + 2 * w - 1) ≤ α * (1 + 2 * w - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hy.2]) hα_pos.le
    linarith [h2αw]
  have hlo_lt_hi : ∀ y ∈ Icc (-1 : ℝ) 1, -1 + H (-y) ≤ 1 - H y := by
    intro y hy
    have h1 := hH_lt_one y hy
    have h2 := hH_lt_one (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    linarith
  have hslice : ∀ y ∈ Icc (-1 : ℝ) 1,
      {x : ℝ | (x, y) ∈ S} = Icc (-1 + H (-y)) (1 - H y) := by
    intro y hy; ext x
    have hc1 : c - α * y = 1 - α * (y + 2 * w - 1) := by dsimp only [c]; ring
    have hc2 : -c - α * y = -1 + α * (-y + 2 * w - 1) := by dsimp only [c]; ring
    simp only [S, H, mem_ofPred_eq, mem_Icc, abs_le]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hd1, hd2⟩
      constructor
      · rw [add_max, add_zero]; exact max_le (by linarith) (by linarith)
      · rw [le_sub_comm]; exact max_le (by linarith) (by linarith)
    · rintro ⟨hx1, hx2⟩
      rw [add_max, add_zero] at hx1
      rw [le_sub_comm] at hx2
      have h1a : -1 + α * (-y + 2 * w - 1) ≤ x := (max_le_iff.mp hx1).1
      have h1b : -1 ≤ x := (max_le_iff.mp hx1).2
      have h2a : α * (y + 2 * w - 1) ≤ 1 - x := (max_le_iff.mp hx2).1
      have h2b : 0 ≤ 1 - x := (max_le_iff.mp hx2).2
      exact ⟨⟨h1b, by linarith⟩, hy, by linarith, by linarith⟩
  -- Explicit 1D moments of H on [-1, 1]: H(y) = 0 on [-1, 1 - 2w], α(y + 2w - 1) on [1 - 2w, 1].
  have hH_cont : Continuous H :=
    ((continuous_const.mul ((continuous_id.add continuous_const).sub continuous_const)).max continuous_const)
  have hsplitH : ∀ (g : ℝ → ℝ), Continuous g → (∀ y ∈ Icc (-1 : ℝ) (1 - 2 * w), g y = 0) →
      (∫ y in (-1 : ℝ)..1, g y) = ∫ y in (1 - 2 * w)..1, g y := by
    intro g hg hg0
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (-1) (1 - 2 * w))
      (hg.intervalIntegrable (μ := volume) (1 - 2 * w) 1)).symm
    have hz : (∫ y in (-1 : ℝ)..(1 - 2 * w), g y) = 0 := by
      have : (∫ y in (-1 : ℝ)..(1 - 2 * w), g y) = ∫ _y in (-1 : ℝ)..(1 - 2 * w), (0 : ℝ) :=
        intervalIntegral.integral_congr fun y hy => by
          rw [uIcc_of_le (by linarith)] at hy; exact hg0 y hy
      rw [this, intervalIntegral.integral_zero]
    rw [h1, hz, zero_add]
  have hH_zero_left : ∀ y ∈ Icc (-1 : ℝ) (1 - 2 * w), H y = 0 := by
    intro y hy; simp only [H, max_eq_right_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hα_pos.le (by linarith [hy.2])
  have hH_pos_right : ∀ y ∈ Icc (1 - 2 * w) 1, H y = α * (y + 2 * w - 1) := by
    intro y hy; simp only [H, max_eq_left_iff]
    exact mul_nonneg hα_pos.le (by linarith [hy.1])
  have hH_pow_int : ∀ k : ℕ, 1 ≤ k →
      (∫ y in (-1 : ℝ)..1, (H y) ^ k) = α ^ k * (2 * w) ^ (k + 1) / ((k : ℝ) + 1) := by
    intro k hk
    rw [hsplitH (fun y => (H y) ^ k) (hH_cont.pow k) (fun y hy => by rw [hH_zero_left y hy, zero_pow (by omega)])]
    have hcongr : (∫ y in (1 - 2 * w)..1, (H y) ^ k) =
        ∫ y in (1 - 2 * w)..1, α ^ k * (y + (2 * w - 1)) ^ k := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      rw [hH_pos_right y hy, mul_pow]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hshift := intervalIntegral.integral_comp_add_right (fun u : ℝ => u ^ k) (2 * w - 1)
      (a := 1 - 2 * w) (b := 1)
    have ha_eq : (1 - 2 * w) + (2 * w - 1) = 0 := by ring
    have hb_eq : 1 + (2 * w - 1) = 2 * w := by ring
    rw [hshift, ha_eq, hb_eq, integral_pow, zero_pow (by omega), sub_zero]
    ring
  have hH1 : (∫ y in (-1 : ℝ)..1, H y) = 2 * a := by
    have := hH_pow_int 1 (by omega)
    simp only [pow_one, Nat.cast_one] at this
    rw [this]; dsimp only [α]; field_simp [hw0.ne']; ring
  have hH2 : (∫ y in (-1 : ℝ)..1, (H y) ^ 2) = 8 * a ^ 2 / (3 * w) := by
    have := hH_pow_int 2 (by omega)
    rw [this]; dsimp only [α]; push_cast; field_simp [hw0.ne']; ring
  have hH3 : (∫ y in (-1 : ℝ)..1, (H y) ^ 3) = 4 * a ^ 3 / w ^ 2 := by
    have := hH_pow_int 3 (by omega)
    rw [this]; dsimp only [α]; push_cast; field_simp [hw0.ne']; ring
  have hH_neg_int : ∀ (f : ℝ → ℝ), (∫ y in (-1 : ℝ)..1, f (-y)) = ∫ y in (-1 : ℝ)..1, f y := by
    intro f
    have h := intervalIntegral.integral_comp_neg f (a := -1) (b := 1)
    simp
  have hH_y2 : (∫ y in (-1 : ℝ)..1, (3 * y ^ 2 - 1) * H y) = 4 * a * (1 - w) ^ 2 := by
    rw [hsplitH (fun y => (3 * y ^ 2 - 1) * H y)
      (((continuous_const.mul (continuous_pow 2)).sub continuous_const).mul hH_cont)
      (fun y hy => by rw [hH_zero_left y hy, mul_zero])]
    have hcongr : (∫ y in (1 - 2 * w)..1, (3 * y ^ 2 - 1) * H y) =
        ∫ y in (1 - 2 * w)..1, α * (3 * y ^ 3 + 3 * (2 * w - 1) * y ^ 2 - y - (2 * w - 1)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      rw [hH_pos_right y hy]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hpoly : (∫ y in (1 - 2 * w)..1,
        (3 * y ^ 3 + 3 * (2 * w - 1) * y ^ 2 - y - (2 * w - 1))) = 4 * w ^ 2 * (1 - w) ^ 2 := by
      have hint3 : IntervalIntegrable (fun y : ℝ => 3 * y ^ 3) volume (1 - 2 * w) 1 :=
        (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun y : ℝ => 3 * (2 * w - 1) * y ^ 2) volume (1 - 2 * w) 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
      have hint1 : IntervalIntegrable (fun y : ℝ => y) volume (1 - 2 * w) 1 :=
        continuous_id.intervalIntegrable _ _
      have hint0 : IntervalIntegrable (fun _ : ℝ => 2 * w - 1) volume (1 - 2 * w) 1 :=
        continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub ((hint3.add hint2).sub hint1) hint0,
        intervalIntegral.integral_sub (hint3.add hint2) hint1,
        intervalIntegral.integral_add hint3 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring
    rw [hpoly]; dsimp only [α]; field_simp [hw0.ne']
  -- Fubini on S integrating x first, then y ∈ [-1, 1]
  have hfubini : ∀ (F : ℝ × ℝ → ℝ), Continuous F →
      (∫ p in S, F p) = ∫ y in (-1 : ℝ)..1, ∫ x in (-1 + H (-y))..(1 - H y), F (x, y) := by
    intro F hF
    rw [← integral_indicator hSm]
    have hintS : Integrable (S.indicator F) volume := by
      rw [integrable_indicator_iff hSm]
      exact hF.continuousOn.integrableOn_compact hS_compact
    rw [Measure.volume_eq_prod, integral_prod_symm _ hintS]
    have hinner : ∀ y : ℝ, (∫ x : ℝ, S.indicator F (x, y)) =
        (Icc (-1 : ℝ) 1).indicator (fun t => ∫ x in (-1 + H (-t))..(1 - H t), F (x, t)) y := by
      intro y
      by_cases hy : y ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hy]
        have hfun : (fun x : ℝ => S.indicator F (x, y)) =
            (Icc (-1 + H (-y)) (1 - H y)).indicator (fun x => F (x, y)) := by
          ext x
          by_cases hx : (x, y) ∈ S
          · have hx' : x ∈ Icc (-1 + H (-y)) (1 - H y) := by rw [← hslice y hy]; exact hx
            simp [hx, hx']
          · have hx' : x ∉ Icc (-1 + H (-y)) (1 - H y) := by rw [← hslice y hy]; exact hx
            simp [hx, hx']
        rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (hlo_lt_hi y hy)]
      · rw [indicator_of_notMem hy]
        have hzero : (fun x : ℝ => S.indicator F (x, y)) = 0 := by
          ext x; have hnot : (x, y) ∉ S := fun hm => hy hm.2.1; simp [hnot]
        simp [hzero]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  -- 1. Volume of S
  have hvolS : volume.real S = 4 * (1 - a) := by
    have h1 : volume.real S = ∫ p in S, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [h1, hfubini (fun _ => 1) continuous_const]
    have hsimp : (fun y : ℝ => ∫ _x in (-1 + H (-y))..(1 - H y), (1 : ℝ)) =
        fun y => 2 - H y - H (-y) := by
      ext y; rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    rw [hsimp, intervalIntegral.integral_sub
        ((continuous_const.intervalIntegrable _ _).sub (hH_cont.intervalIntegrable _ _))
        ((by fun_prop : Continuous fun y => H (-y)).intervalIntegrable _ _),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hH_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, hH_neg_int H, hH1]
    ring
  -- 2. Score integral on S
  have hscoreS : (∫ p in S, (3 * p.1 ^ 2 - 1) + (3 * p.2 ^ 2 - 1)) = -4 * (2 * a - 4 * a ^ 2) := by
    rw [hfubini (fun p => (3 * p.1 ^ 2 - 1) + (3 * p.2 ^ 2 - 1)) (by fun_prop)]
    have hinner : ∀ y : ℝ,
        (∫ x in (-1 + H (-y))..(1 - H y), (3 * x ^ 2 - 1) + (3 * y ^ 2 - 1)) =
        -(2 * H y - 3 * H y ^ 2 + H y ^ 3) - (2 * H (-y) - 3 * H (-y) ^ 2 + H (-y) ^ 3) +
        (3 * y ^ 2 - 1) * (2 - H y - H (-y)) := by
      intro y
      have h1 : IntervalIntegrable (fun x : ℝ => 3 * x ^ 2) volume (-1 + H (-y)) (1 - H y) :=
        (by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-1 + H (-y)) (1 - H y) :=
        continuous_const.intervalIntegrable _ _
      have h3 : IntervalIntegrable (fun _ : ℝ => 3 * y ^ 2 - 1) volume (-1 + H (-y)) (1 - H y) :=
        continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, integral_pow,
        intervalIntegral.integral_const, intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring
    simp_rw [hinner]
    let f1 : ℝ → ℝ := fun y => 2 * H y - 3 * H y ^ 2 + H y ^ 3
    let f2 : ℝ → ℝ := fun y => (3 * y ^ 2 - 1) * H y
    have hf1_cont : Continuous f1 := by unfold f1; fun_prop
    have hf2_cont : Continuous f2 := by unfold f2; fun_prop
    have hrew : (fun y : ℝ => -(2 * H y - 3 * H y ^ 2 + H y ^ 3) -
          (2 * H (-y) - 3 * H (-y) ^ 2 + H (-y) ^ 3) + (3 * y ^ 2 - 1) * (2 - H y - H (-y))) =
        fun y => (-f1 y - f1 (-y)) + (2 * (3 * y ^ 2 - 1) - f2 y - f2 (-y)) := by
      ext y; simp only [f1, f2]; ring
    have hi_f1 : IntervalIntegrable (fun y => -f1 y) volume (-1) 1 :=
      (by fun_prop : Continuous fun y => -f1 y).intervalIntegrable _ _
    have hi_f1n : IntervalIntegrable (fun y => f1 (-y)) volume (-1) 1 :=
      (by fun_prop : Continuous fun y => f1 (-y)).intervalIntegrable _ _
    have hi_p : IntervalIntegrable (fun y : ℝ => 2 * (3 * y ^ 2 - 1)) volume (-1) 1 :=
      (by fun_prop : Continuous fun y : ℝ => 2 * (3 * y ^ 2 - 1)).intervalIntegrable _ _
    have hi_f2 : IntervalIntegrable f2 volume (-1) 1 := hf2_cont.intervalIntegrable _ _
    have hi_f2n : IntervalIntegrable (fun y => f2 (-y)) volume (-1) 1 :=
      (by fun_prop : Continuous fun y => f2 (-y)).intervalIntegrable _ _
    rw [hrew,
      intervalIntegral.integral_add (hi_f1.sub hi_f1n) ((hi_p.sub hi_f2).sub hi_f2n),
      intervalIntegral.integral_sub hi_f1 hi_f1n,
      intervalIntegral.integral_neg,
      intervalIntegral.integral_sub (hi_p.sub hi_f2) hi_f2n,
      intervalIntegral.integral_sub hi_p hi_f2,
      hH_neg_int f1, hH_neg_int f2]
    have hzero_score : (∫ y in (-1 : ℝ)..1, 2 * (3 * y ^ 2 - 1)) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub ((by fun_prop : Continuous fun y : ℝ => 3 * y ^ 2).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
      norm_num
    have hf1_val : (∫ y in (-1 : ℝ)..1, f1 y) = 4 * a - 8 * a ^ 2 / w + 4 * a ^ 3 / w ^ 2 := by
      simp only [f1]
      rw [intervalIntegral.integral_add
          (((by fun_prop : Continuous fun y => 2 * H y).intervalIntegrable _ _).sub
            ((by fun_prop : Continuous fun y => 3 * H y ^ 2).intervalIntegrable _ _))
          ((by fun_prop : Continuous fun y => H y ^ 3).intervalIntegrable _ _),
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun y => 2 * H y).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun y => 3 * H y ^ 2).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hH1, hH2, hH3]
      ring
    rw [hzero_score, hf1_val, show (∫ y in (-1 : ℝ)..1, f2 y) = 4 * a * (1 - w) ^ 2 from hH_y2]
    have hgoal : -(4 * a - 8 * a ^ 2 / w + 4 * a ^ 3 / w ^ 2) -
        (4 * a - 8 * a ^ 2 / w + 4 * a ^ 3 / w ^ 2) +
        (0 - 4 * a * (1 - w) ^ 2 - 4 * a * (1 - w) ^ 2) = -4 * (2 * a - 4 * a ^ 2) := by
      rw [← hwa]
      field_simp [hw0.ne']
      ring
    exact hgoal
  exact ⟨hvolS, hscoreS⟩

/-- **Theorem 11.1 Part 2 (§11 oblique example).** -/
theorem theorem_11_1_example :
    ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a → a < 1 / 4 →
      ∃ K : Set (Space n), SymmBody K ∧ K ⊆ cube n ∧
        missingFrac K = a ∧ missingTrace K = 2 * a - 4 * a ^ 2 := by
  intro n hn a ha0 ha1
  let w : ℝ := (1 + Real.sqrt (1 - 4 * a)) / 2
  have hdisc : 0 < 1 - 4 * a := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * a) := Real.sqrt_pos.mpr hdisc
  have hsqrt_lt : Real.sqrt (1 - 4 * a) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hw1 : 1 / 2 < w := by dsimp only [w]; linarith
  have hw2 : w < 1 := by dsimp only [w]; linarith
  have hwa : w * (1 - w) = a := by
    dsimp only [w]
    have hsq : Real.sqrt (1 - 4 * a) ^ 2 = 1 - 4 * a := Real.sq_sqrt hdisc.le
    nlinarith
  let α : ℝ := a / w ^ 2
  let c : ℝ := 1 - α * (2 * w - 1)
  have hc_pos : 0 < c := by
    have hw0 : 0 < w := by linarith
    have hα_eq : α = (1 - w) / w := by dsimp only [α]; rw [← hwa]; field_simp [hw0.ne']
    have : c = (2 * w ^ 2 - 2 * w + 1) / w := by dsimp only [c]; rw [hα_eq]; field_simp [hw0.ne']; ring
    rw [this]
    exact div_pos (by nlinarith [sq_nonneg (w - 1 / 2)]) hw0
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
  let K : Set (Space n) := {x ∈ cube n | |x i0 + α * x i1| ≤ c}
  have hK_sub : K ⊆ cube n := fun _ hx => hx.1
  have hK_closed : IsClosed K :=
    (Witnesses.cube_symmBody n).compact.isClosed.inter
      (isClosed_le (((continuous_apply i0).add (continuous_const.mul (continuous_apply i1))).abs)
        continuous_const)
  have hK_symm : SymmBody K := by
    refine ⟨⟨IsCompact.of_isClosed_subset (Witnesses.cube_symmBody n).compact hK_closed hK_sub, ?_, ?_⟩, ?_⟩
    · intro x hx y hy s t hs ht hst
      refine ⟨(Witnesses.cube_symmBody n).convex hx.1 hy.1 hs ht hst, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : (s * x i0 + t * y i0) + α * (s * x i1 + t * y i1) =
          s * (x i0 + α * x i1) + t * (y i0 + α * y i1) := by ring
      rw [hlin]
      calc |s * (x i0 + α * x i1) + t * (y i0 + α * y i1)|
          ≤ |s * (x i0 + α * x i1)| + |t * (y i0 + α * y i1)| := abs_add_le _ _
        _ = s * |x i0 + α * x i1| + t * |y i0 + α * y i1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ ≤ s * c + t * c := by nlinarith [hx.2, hy.2]
        _ = c := by nlinarith
    · refine ⟨0, ?_⟩
      have hopen : IsOpen ({x : Space n | x ∈ interior (cube n) ∧ |x i0 + α * x i1| < c}) :=
        isOpen_interior.inter
          (isOpen_lt (((continuous_apply i0).add (continuous_const.mul (continuous_apply i1))).abs)
            continuous_const)
      have hsub : {x : Space n | x ∈ interior (cube n) ∧ |x i0 + α * x i1| < c} ⊆ K :=
        fun x hx => ⟨interior_subset hx.1, hx.2.le⟩
      refine interior_maximal hsub hopen ⟨?_, by simpa using hc_pos⟩
      have hopenQ : IsOpen (Set.univ.pi fun _ : Fin n => Ioo (-1 : ℝ) 1) :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
      have hsubQ : (Set.univ.pi fun _ : Fin n => Ioo (-1 : ℝ) 1) ⊆ cube n := by
        intro x hx; rw [Witnesses.cube_eq_pi]; intro i _; exact Ioo_subset_Icc_self (hx i (mem_univ i))
      exact interior_maximal hsubQ hopenQ (fun _ _ => by simp only [Pi.zero_apply]; norm_num)
    · intro x hx
      refine ⟨(Witnesses.cube_symmBody n).symm x hx.1, ?_⟩
      have : (-x) i0 + α * (-x) i1 = -(x i0 + α * x i1) := by simp; ring
      rw [this, abs_neg]; exact hx.2
  -- Split Space n ≃ᵐ (ℝ × ℝ) × ({j : Fin n // j ≠ i0 ∧ j ≠ i1} → ℝ)
  let Rest := {j : Fin n // j ≠ i0 ∧ j ≠ i1}
  let splitEquiv : Space n ≃ (ℝ × ℝ) × (Rest → ℝ) :=
    { toFun := fun x => ((x i0, x i1), fun j => x j.val)
      invFun := fun p j =>
        if h0 : j = i0 then p.1.1
        else if h1 : j = i1 then p.1.2
        else p.2 ⟨j, h0, h1⟩
      left_inv := fun x => by
        ext j
        by_cases h0 : j = i0
        · simp [h0]
        · by_cases h1 : j = i1
          · subst h1; simp [hi01.symm]
          · simp [h0, h1]
      right_inv := fun ⟨⟨u, v⟩, r⟩ => by
        ext
        · simp
        · simp [hi01.symm]
        · rename_i j
          simp [j.2.1, j.2.2] }
  let e : Space n ≃ᵐ (ℝ × ℝ) × (Rest → ℝ) :=
    { toEquiv := splitEquiv
      measurable_toFun := by
        refine Measurable.prodMk (Measurable.prodMk (measurable_pi_apply i0) (measurable_pi_apply i1))
          (measurable_pi_iff.mpr fun j => measurable_pi_apply j.val)
      measurable_invFun := by
        refine measurable_pi_iff.mpr fun j => ?_
        by_cases h0 : j = i0
        · subst h0
          have : (fun p : (ℝ × ℝ) × (Rest → ℝ) => splitEquiv.symm p i0) = fun p => p.1.1 := by
            ext p; simp [splitEquiv]
          rw [this]; fun_prop
        · by_cases h1 : j = i1
          · subst h1
            have : (fun p : (ℝ × ℝ) × (Rest → ℝ) => splitEquiv.symm p i1) = fun p => p.1.2 := by
              ext p; simp [splitEquiv, hi01.symm]
            rw [this]; fun_prop
          · have : (fun p : (ℝ × ℝ) × (Rest → ℝ) => splitEquiv.symm p j) =
                fun p => p.2 ⟨j, h0, h1⟩ := by
              ext p; simp [splitEquiv, h0, h1]
            rw [this]
            exact (measurable_pi_apply (⟨j, h0, h1⟩ : Rest)).comp measurable_snd }
  -- Verify e is MeasurePreserving via Equiv (Fin n ≃ Fin 2 ⊕ Rest)
  have hmp : MeasurePreserving e volume volume := by
    let idx : Fin n ≃ (Fin 2 ⊕ Rest) :=
      { toFun := fun j =>
          if h0 : j = i0 then Sum.inl 0
          else if h1 : j = i1 then Sum.inl 1
          else Sum.inr ⟨j, h0, h1⟩
        invFun := fun s => match s with
          | Sum.inl 0 => i0
          | Sum.inl 1 => i1
          | Sum.inr j => j.val
        left_inv := fun j => by
          by_cases h0 : j = i0
          · simp [h0]
          · by_cases h1 : j = i1
            · subst h1; simp [hi01.symm]
            · simp [h0, h1]
        right_inv := fun s => by
          rcases s with k | j
          · fin_cases k
            · simp
            · simp [hi01.symm]
          · simp [j.2.1, j.2.2] }
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) idx) volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ => ℝ) idx
    have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Rest => ℝ))
        volume volume :=
      volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Rest => ℝ)
    have h3 : MeasurePreserving (MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow
        (MeasurableEquiv.refl (Rest → ℝ))) volume volume :=
      (volume_preserving_finTwoArrow ℝ).prod (MeasurePreserving.id volume)
    have hcomp : (⇑((MeasurableEquiv.piCongrLeft (fun _ => ℝ) idx).trans
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Rest => ℝ)).trans
          (MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow
            (MeasurableEquiv.refl (Rest → ℝ)))))) = ⇑e := by
      funext x
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun j => ?_) <;>
        simp [e, splitEquiv, idx, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
          MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
          MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo,
          Equiv.piCongrLeft_apply_eq_cast]
    have h123 : MeasurePreserving (⇑((MeasurableEquiv.piCongrLeft (fun _ => ℝ) idx).trans
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Rest => ℝ)).trans
          (MeasurableEquiv.prodCongr MeasurableEquiv.finTwoArrow
            (MeasurableEquiv.refl (Rest → ℝ)))))) volume volume :=
      h3.comp (h2.comp h1)
    rwa [hcomp] at h123
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 ∧ |p.1 + α * p.2| ≤ c}
  let Qrest : Set (Rest → ℝ) := Set.univ.pi fun _ : Rest => Icc (-1 : ℝ) 1
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1} := isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} := isClosed_Icc.preimage continuous_snd
    have h3 : IsClosed {p : ℝ × ℝ | |p.1 + α * p.2| ≤ c} :=
      isClosed_le ((continuous_fst.add (continuous_const.mul continuous_snd)).abs) continuous_const
    exact h1.inter (h2.inter h3)
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hS_closed
      (fun p hp => ⟨hp.1, hp.2.1⟩)
  have hQrest_compact : IsCompact Qrest := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_pre : K = e ⁻¹' (S ×ˢ Qrest) := by
    ext x
    simp only [K, S, Qrest, e, splitEquiv, mem_ofPred_eq, mem_preimage, mem_prod,
      Witnesses.cube_eq_pi, mem_univ_pi]
    constructor
    · rintro ⟨hx, hcond⟩
      exact ⟨⟨hx i0, hx i1, hcond⟩, fun j => hx j.val⟩
    · rintro ⟨⟨h0, h1, hcond⟩, hrest⟩
      refine ⟨fun j => ?_, hcond⟩
      by_cases hj0 : j = i0
      · subst hj0; exact h0
      · by_cases hj1 : j = i1
        · subst hj1; exact h1
        · exact hrest ⟨j, hj0, hj1⟩
  have hcard_rest : Fintype.card Rest = n - 2 := by
    have h1 : Fintype.card (Fin 2 ⊕ Rest) = Fintype.card (Fin n) := by
      have : Fintype.card Rest + 2 = n := by
        have hsub : Fintype.card {j : Fin n // j ∉ ({i0, i1} : Finset (Fin n))} =
            n - ({i0, i1} : Finset (Fin n)).card := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        have hcard2 : ({i0, i1} : Finset (Fin n)).card = 2 := Finset.card_pair hi01
        have heq : Fintype.card Rest = Fintype.card {j : Fin n // j ∉ ({i0, i1} : Finset (Fin n))} := by
          refine Fintype.card_congr ⟨fun j => ⟨j.1, by simp [j.2.1, j.2.2]⟩,
            fun j => ⟨j.1, by have := j.2; simp at this; exact this⟩,
            fun _ => rfl, fun _ => rfl⟩
        rw [heq, hsub, hcard2]; omega
      simp [Fintype.card_sum, Fintype.card_fin]; omega
    simp [Fintype.card_sum, Fintype.card_fin] at h1; omega
  have hvol_Qrest : volume.real Qrest = (2 : ℝ) ^ (n - 2) := by
    have hIcc : Qrest = Icc (fun _ : Rest => (-1 : ℝ)) (fun _ : Rest => (1 : ℝ)) := by
      ext r; simp [Qrest, mem_Icc, Pi.le_def]
    rw [hIcc, Measure.real, Real.volume_Icc_pi_toReal (fun _ => by norm_num)]
    simp [hcard_rest]; norm_num
  obtain ⟨hvolS, hscoreS⟩ := oblique_2d_calc a w ha0 hw1 hw2 hwa
  have hvolK : vol K = (2 : ℝ) ^ n * (1 - a) := by
    unfold vol
    rw [Measure.real, hK_pre, hmp.measure_preimage
      (hS_closed.measurableSet.prod hQrest_compact.isClosed.measurableSet).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    change volume.real S * volume.real Qrest = (2 : ℝ) ^ n * (1 - a)
    rw [hvolS, hvol_Qrest]
    have hpow : (4 : ℝ) * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ n = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2) := by
        rw [← pow_add, show 2 + (n - 2) = n by omega]
      linarith
    rw [← hpow]; ring
  have hmissingFrac : missingFrac K = a := by
    rw [missingFrac, volFrac, hvolK]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2ne]; ring
  -- Now compute missingTrace K via missingTrace_eq_volFrac_mul or coordinate scores
  have hscoreK : (∫ x in K, ∑ i : Fin n, coordScore i x) = -((2 : ℝ) ^ n * (2 * a - 4 * a ^ 2)) := by
    have hKm : MeasurableSet K := hK_closed.measurableSet
    have hprod_m : MeasurableSet (S ×ˢ Qrest) :=
      hS_closed.measurableSet.prod hQrest_compact.isClosed.measurableSet
    rw [← integral_indicator hKm]
    have hfun : K.indicator (fun x => ∑ i : Fin n, coordScore i x) =
        ((S ×ˢ Qrest).indicator fun q : (ℝ × ℝ) × (Rest → ℝ) =>
          ((3 * q.1.1 ^ 2 - 1) + (3 * q.1.2 ^ 2 - 1)) + ∑ j : Rest, (3 * (q.2 j) ^ 2 - 1)) ∘ e := by
      ext x
      have hx : x ∈ K ↔ e x ∈ S ×ˢ Qrest := by rw [hK_pre]; rfl
      by_cases hmem : x ∈ K
      · simp only [indicator_of_mem hmem, Function.comp_apply, indicator_of_mem (hx.mp hmem), e,
          splitEquiv]
        have hsum_split : (∑ i : Fin n, coordScore i x) =
            (coordScore i0 x + coordScore i1 x) + ∑ j : Rest, coordScore j.val x := by
          have hpair : ∑ i ∈ ({i0, i1} : Finset (Fin n)), coordScore i x =
              coordScore i0 x + coordScore i1 x := Finset.sum_pair hi01
          rw [← Finset.sum_add_sum_compl ({i0, i1} : Finset (Fin n)), hpair]
          congr 1
          refine Finset.sum_bij (fun i hi => ⟨i, by simp at hi; exact hi⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, by simp [j.2.1, j.2.2], rfl⟩) (fun _ _ => rfl)
        simpa [coordScore] using hsum_split
      · simp [hmem, mt hx.mpr hmem]
    rw [hfun]
    have hcomp_int : (∫ x : Space n,
        (((S ×ˢ Qrest).indicator fun q : (ℝ × ℝ) × (Rest → ℝ) =>
          ((3 * q.1.1 ^ 2 - 1) + (3 * q.1.2 ^ 2 - 1)) + ∑ j : Rest, (3 * (q.2 j) ^ 2 - 1)) ∘ e) x) =
        ∫ q : (ℝ × ℝ) × (Rest → ℝ), (S ×ˢ Qrest).indicator (fun q =>
          ((3 * q.1.1 ^ 2 - 1) + (3 * q.1.2 ^ 2 - 1)) + ∑ j : Rest, (3 * (q.2 j) ^ 2 - 1)) q :=
      hmp.integral_comp e.measurableEmbedding _
    rw [hcomp_int, integral_indicator hprod_m, Measure.volume_eq_prod]
    have hint1 : IntegrableOn (fun q : (ℝ × ℝ) × (Rest → ℝ) =>
        (3 * q.1.1 ^ 2 - 1) + (3 * q.1.2 ^ 2 - 1)) (S ×ˢ Qrest) (volume.prod volume) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact (hS_compact.prod hQrest_compact)
    have hint2 : IntegrableOn (fun q : (ℝ × ℝ) × (Rest → ℝ) =>
        ∑ j : Rest, (3 * (q.2 j) ^ 2 - 1)) (S ×ˢ Qrest) (volume.prod volume) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact (hS_compact.prod hQrest_compact)
    rw [integral_add hint1 hint2]
    have hpart1 : (∫ q in S ×ˢ Qrest, (3 * q.1.1 ^ 2 - 1) + (3 * q.1.2 ^ 2 - 1) ∂(volume.prod volume)) =
        (∫ p in S, (3 * p.1 ^ 2 - 1) + (3 * p.2 ^ 2 - 1)) * volume.real Qrest := by
      have h1 : (fun q : (ℝ × ℝ) × (Rest → ℝ) => (3 * q.1.1 ^ 2 - 1) + (3 * q.1.2 ^ 2 - 1)) =
          fun q => ((3 * q.1.1 ^ 2 - 1) + (3 * q.1.2 ^ 2 - 1)) * (1 : ℝ) := by ext q; ring
      rw [h1, setIntegral_prod_mul (f := fun p : ℝ × ℝ => (3 * p.1 ^ 2 - 1) + (3 * p.2 ^ 2 - 1))
        (g := fun _ : Rest → ℝ => (1 : ℝ))]
      simp [Measure.real]
    have hpart2 : (∫ q in S ×ˢ Qrest, ∑ j : Rest, (3 * (q.2 j) ^ 2 - 1) ∂(volume.prod volume)) = 0 := by
      have h2 : (fun q : (ℝ × ℝ) × (Rest → ℝ) => ∑ j : Rest, (3 * (q.2 j) ^ 2 - 1)) =
          fun q => (1 : ℝ) * ∑ j : Rest, (3 * (q.2 j) ^ 2 - 1) := by ext q; ring
      rw [h2, setIntegral_prod_mul (f := fun _ : ℝ × ℝ => (1 : ℝ))
        (g := fun r : Rest → ℝ => ∑ j : Rest, (3 * (r j) ^ 2 - 1))]
      suffices h0 : (∫ r in Qrest, ∑ j : Rest, (3 * (r j) ^ 2 - 1)) = 0 by rw [h0, mul_zero]
      have hterm : ∀ j : Rest, (∫ r in Qrest, (3 * (r j) ^ 2 - 1)) = 0 := by
        intro j
        rw [← integral_indicator hQrest_compact.isClosed.measurableSet]
        have hrew : Qrest.indicator (fun r : Rest → ℝ => 3 * (r j) ^ 2 - 1) =
            fun r => 3 * (∏ k : Rest, (if k = j then (r k) ^ 2 else 1) *
                (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k)) -
              (∏ k : Rest, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k)) := by
          ext r
          by_cases hr : r ∈ Qrest
          · have hrk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k) = 1 :=
              fun k => indicator_of_mem (hr k (mem_univ k)) _
            simp only [indicator_of_mem hr, hrk, mul_one, Finset.prod_ite_eq', Finset.mem_univ,
              ↓reduceIte, Finset.prod_const_one]
          · rw [indicator_of_notMem hr]
            have hr' : ∃ k : Rest, r k ∉ Icc (-1 : ℝ) 1 := by
              by_contra hall; exact hr fun k _ => by_contra fun hk => hall ⟨k, hk⟩
            obtain ⟨k, hk⟩ := hr'
            have h1 : (∏ k : Rest, (if k = j then (r k) ^ 2 else 1) *
                (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
            have h2 : (∏ k : Rest, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
            rw [h1, h2]; ring
        rw [hrew]
        have hintA : Integrable (fun r : Rest → ℝ => ∏ k : Rest, (if k = j then (r k) ^ 2 else 1) *
            (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k)) := by
          have heq : (fun r : Rest → ℝ => ∏ k : Rest, (if k = j then (r k) ^ 2 else 1) *
              (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k)) =
              Qrest.indicator (fun r => (r j) ^ 2) := by
            ext r
            by_cases hr : r ∈ Qrest
            · have hrk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k) = 1 :=
                fun k => indicator_of_mem (hr k (mem_univ k)) _
              simp [hr, hrk, Finset.prod_ite_eq']
            · rw [indicator_of_notMem hr]
              have hr' : ∃ k : Rest, r k ∉ Icc (-1 : ℝ) 1 := by
                by_contra hall; exact hr fun k _ => by_contra fun hk => hall ⟨k, hk⟩
              obtain ⟨k, hk⟩ := hr'
              exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
          rw [heq, integrable_indicator_iff hQrest_compact.isClosed.measurableSet]
          exact ((continuous_apply j).pow 2).continuousOn.integrableOn_compact hQrest_compact
        have hintB : Integrable (fun r : Rest → ℝ => ∏ k : Rest,
            (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k)) := by
          have heq : (fun r : Rest → ℝ => ∏ k : Rest,
              (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k)) = Qrest.indicator (fun _ => 1) := by
            ext r
            by_cases hr : r ∈ Qrest
            · have hrk : ∀ k, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (r k) = 1 :=
                fun k => indicator_of_mem (hr k (mem_univ k)) _
              simp [hr, hrk]
            · rw [indicator_of_notMem hr]
              have hr' : ∃ k : Rest, r k ∉ Icc (-1 : ℝ) 1 := by
                by_contra hall; exact hr fun k _ => by_contra fun hk => hall ⟨k, hk⟩
              obtain ⟨k, hk⟩ := hr'
              exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
          rw [heq, integrable_indicator_iff hQrest_compact.isClosed.measurableSet]
          exact continuousOn_const.integrableOn_compact hQrest_compact
        have hpi1 := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Rest => (volume : Measure ℝ))
          (fun k t => (if k = j then t ^ 2 else 1) * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t)
        have hpi2 := MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Rest => (volume : Measure ℝ))
          (fun (_ : Rest) t => (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t)
        have hI1 : (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 2 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Icc]; norm_num
        have hI2 : (∫ t : ℝ, t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = 2 / 3 := by
          have heq : (fun t : ℝ => t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
              (Icc (-1 : ℝ) 1).indicator (fun t : ℝ => t ^ 2) := by
            ext t; by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
          rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
          norm_num
        rw [integral_sub (hintA.const_mul 3) hintB, integral_const_mul,
          show (volume : Measure (Rest → ℝ)) = Measure.pi (fun _ : Rest => (volume : Measure ℝ)) from rfl,
          hpi1, hpi2]
        have hp1 : (∏ k : Rest, ∫ t : ℝ, (if k = j then t ^ 2 else 1) *
            (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) = (2 : ℝ) ^ Fintype.card Rest / 3 := by
          have htk : ∀ k : Rest, (∫ t : ℝ, (if k = j then t ^ 2 else 1) *
              (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
              (if k = j then (1 / 3 : ℝ) else 1) * 2 := by
            intro k; by_cases hk : k = j
            · subst hk; simp [hI2]; ring
            · simp [hk, hI1]
          simp_rw [htk]
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const, Finset.card_univ]
          simp [div_eq_mul_inv, mul_comm]
        have hp2 : (∏ _k : Rest, ∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) t) =
            (2 : ℝ) ^ Fintype.card Rest := by simp [hI1]
        rw [hp1, hp2]; ring
      have hfin : ∀ s : Finset Rest, (∫ r in Qrest, ∑ j ∈ s, (3 * (r j) ^ 2 - 1)) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb ih =>
          have h1 : IntegrableOn (fun r : Rest → ℝ => 3 * (r b) ^ 2 - 1) Qrest volume :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_compact hQrest_compact
          have h2 : IntegrableOn (fun r : Rest → ℝ => ∑ j ∈ t, (3 * (r j) ^ 2 - 1)) Qrest volume :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_compact hQrest_compact
          simp_rw [Finset.sum_insert hb]
          rw [integral_add h1 h2, hterm b, ih, add_zero]
      exact hfin Finset.univ
    rw [hpart1, hpart2, add_zero, hscoreS, hvol_Qrest]
    have hpow : (4 : ℝ) * (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ n = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2) := by
        rw [← pow_add, show 2 + (n - 2) = n by omega]
      linarith
    rw [← hpow]; ring
  have htrace : missingTrace K = 2 * a - 4 * a ^ 2 := by
    rw [missingTrace_eq_volFrac_mul hK_symm.toConvexBody hK_sub]
    have hmean : meanSqRadius K = (∫ x in K, sqNorm x) / vol K := by
      rw [meanSqRadius]
      have hfun : (fun x => sqNorm x * unif K x) = K.indicator (fun x => sqNorm x * (vol K)⁻¹) := by
        ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
      rw [hfun, integral_indicator hK_closed.measurableSet, integral_mul_const, div_eq_mul_inv]
    have hsq_eq : 3 * (∫ x in K, sqNorm x) - (n : ℝ) * vol K =
        ∫ x in K, ∑ i : Fin n, coordScore i x := by
      have hfun : (fun x : Space n => ∑ i : Fin n, coordScore i x) =
          fun x => 3 * sqNorm x - (n : ℝ) := by
        ext x; simp [coordScore, sqNorm, Finset.sum_sub_distrib, Finset.mul_sum]
      have hsq_cont : Continuous (sqNorm (n := n)) := by unfold sqNorm; fun_prop
      have hsq_int : IntegrableOn sqNorm K volume :=
        hsq_cont.continuousOn.integrableOn_compact hK_symm.compact
      rw [hfun, integral_sub (hsq_int.const_mul 3)
        (continuousOn_const.integrableOn_compact hK_symm.compact),
        integral_const_mul, setIntegral_const, smul_eq_mul]
      unfold vol; ring
    have hvne : vol K ≠ 0 := hK_symm.vol_pos.ne'
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [hmean, volFrac]
    have halg : vol K / (2 : ℝ) ^ n * ((n : ℝ) - 3 * ((∫ x in K, sqNorm x) / vol K)) =
        -(3 * (∫ x in K, sqNorm x) - (n : ℝ) * vol K) / (2 : ℝ) ^ n := by
      field_simp [hvne, h2ne]; ring
    rw [halg, hsq_eq, hscoreK]
    field_simp [h2ne]
  exact ⟨K, hK_symm, hK_sub, hmissingFrac, htrace⟩

end CubeTV.Proofs.SecondExample
