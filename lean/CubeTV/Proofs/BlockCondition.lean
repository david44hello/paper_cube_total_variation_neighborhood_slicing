-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.BlockFinite

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Nat Pointwise
namespace CubeTV.Proofs.BlockCondition

/-!
# Section 14 — One-Block Conditional Bound & Theorem 1.5 Part 1 (`th:trace`)

1. `one_block_conditional_bound`: for `1 ≤ k ≤ r` and even log-concave `0 ≤ f ≤ 1` on `Q_k`,
   `c_r * (1 - α) * ∫ |g - α| ≤ ∫ totalScore * g`.
2. `theorem_1_5_lower`: by strong induction on `n` peeling off one block at a time with the
   fixed-threshold invariant `E|f - p₀| ≤ (6 / (c₁ p₀)) E[D(1 - f)] + 3 |p - p₀|`, proves
   `c_r * (volFrac K)^2 * (1 - volFrac K) ≤ missingTrace K`.
-/

private lemma ae_cubeProb_mem (n : ℕ) : ∀ᵐ x ∂(cubeProb n), x ∈ cube n := by
  rw [ae_iff]; unfold cubeProb
  rw [Measure.smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody n).compact.isClosed.measurableSet]
  have h : {a : Space n | a ∉ cube n} ∩ cube n = ∅ := by ext a; simp
  rw [h, measure_empty, smul_zero]

private lemma integral_finset_sum_local {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using integrable_zero α ℝ μ, by simp⟩
  | @insert a t ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add ht_int, by rw [integral_add ha_int ht_int, ht_eq]⟩

/-- A compact convex even subset of `ℝ^k` of positive volume is a `SymmBody`. -/
private lemma symmBody_of_compact_convex_even_vol_pos {k : ℕ} {A : Set (Space k)}
    (hcomp : IsCompact A) (hconv : Convex ℝ A) (heven : ∀ x ∈ A, -x ∈ A) (hvol : 0 < vol A) :
    SymmBody A := by
  refine ⟨⟨hcomp, hconv, ?_⟩, heven⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : A ⊆ frontier A := fun x hx => ⟨subset_closure hx, by rw [hemp]; exact notMem_empty x⟩
  have h0 : volume A = 0 := measure_mono_null hsub (hconv.addHaar_frontier volume)
  rw [vol, Measure.real, h0] at hvol
  simp at hvol

/-- Elementary bound: `(1 - u / 8) ^ 16 ≤ 1 - u` for `0 ≤ u ≤ 1 / 2`. -/
private lemma one_sub_div8_pow16_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 - u / 8) ^ 16 ≤ 1 - u := by
  have h1 : 1 - u / 8 ≤ Real.exp (-(u / 8)) := by linarith [Real.add_one_le_exp (-(u / 8))]
  have h2 : (1 - u / 8) ^ 16 ≤ Real.exp (-2 * u) := by
    have hnn : 0 ≤ 1 - u / 8 := by linarith
    calc (1 - u / 8) ^ 16 ≤ (Real.exp (-(u / 8))) ^ 16 := pow_le_pow_left₀ hnn h1 16
      _ = Real.exp (-2 * u) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have h3 : Real.exp (-2 * u) ≤ 1 - u := by
    have hconv : ConvexOn ℝ univ (fun t : ℝ => Real.exp (-2 * t)) :=
      convexOn_exp.comp_affineMap ((-2 : ℝ) • AffineMap.id ℝ ℝ)
    have hcv := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 2 : ℝ))
      (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 2 * u) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, show 2 * u * (1 / 2 : ℝ) = u by ring,
      Real.exp_zero, mul_one, show -2 * (1 / 2 : ℝ) = -1 by norm_num] at hcv
    have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  exact le_trans h2 h3

/-- Elementary bound: `∫_{Ioi 0} y ^ r * exp (-y) dy ≤ 2 ^ (r + 1) * r!` for any `r : ℕ`. -/
private lemma exp_moment_le (r : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ r * Real.exp (-y)) (Ioi (0 : ℝ)) volume ∧
    (∫ y in Ioi (0 : ℝ), y ^ r * Real.exp (-y)) ≤ (2 : ℝ) ^ (r + 1) * (r ! : ℝ) := by
  have hpt : ∀ y ∈ Ioi (0 : ℝ), y ^ r * Real.exp (-y) ≤ (2 : ℝ) ^ r * (r ! : ℝ) * Real.exp (-(y / 2)) := by
    intro y hy
    have hy0 : 0 ≤ y := hy.le
    have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hy0 (by norm_num : (0 : ℝ) ≤ 2)) (r + 1)
    have hterm : (y / 2) ^ r / (r ! : ℝ) ≤ ∑ i ∈ Finset.range (r + 1), (y / 2) ^ i / (i ! : ℝ) :=
      Finset.single_le_sum (f := fun i => (y / 2) ^ i / (i ! : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))
    have hle : (y / 2) ^ r / (r ! : ℝ) ≤ Real.exp (y / 2) := le_trans hterm hsum
    have hfac_pos : (0 : ℝ) < (r ! : ℝ) := by positivity
    have h2r : (y / 2) ^ r = y ^ r / (2 : ℝ) ^ r := div_pow y 2 r
    rw [h2r, div_div, div_le_iff₀ (by positivity)] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-y)).le
    have hexp : Real.exp (y / 2) * Real.exp (-y) = Real.exp (-(y / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrhs : Real.exp (y / 2) * ((2 : ℝ) ^ r * (r ! : ℝ) * Real.exp (-y)) =
        (2 : ℝ) ^ r * (r ! : ℝ) * Real.exp (-(y / 2)) := by
      rw [← hexp]; ring
    linarith
  have hint_exp : IntegrableOn (fun y : ℝ => Real.exp (-(y / 2))) (Ioi (0 : ℝ)) volume := by
    have hrew : (fun y : ℝ => Real.exp (-(y / 2))) = fun y => Real.exp (-(1 / 2 : ℝ) * y) := by
      ext y; congr 1; ring
    rw [hrew]
    exact integrableOn_exp_mul_Ioi (by norm_num) 0
  have hval_exp : (∫ y in Ioi (0 : ℝ), Real.exp (-(y / 2))) = 2 := by
    have hrew : (fun y : ℝ => Real.exp (-(y / 2))) = fun y => Real.exp (-(1 / 2 : ℝ) * y) := by
      ext y; congr 1; ring
    rw [hrew, integral_exp_mul_Ioi (by norm_num) 0]
    norm_num
  have hint : IntegrableOn (fun y : ℝ => y ^ r * Real.exp (-y)) (Ioi (0 : ℝ)) volume := by
    refine Integrable.mono' (hint_exp.const_mul ((2 : ℝ) ^ r * (r ! : ℝ)))
      (by fun_prop : Continuous fun y : ℝ => y ^ r * Real.exp (-y)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hy.le r) (Real.exp_pos _).le)]
    exact hpt y hy
  refine ⟨hint, ?_⟩
  have hle := setIntegral_mono_on hint (hint_exp.const_mul ((2 : ℝ) ^ r * (r ! : ℝ))) measurableSet_Ioi hpt
  rw [integral_const_mul, hval_exp] at hle
  calc ∫ y in Ioi (0 : ℝ), y ^ r * Real.exp (-y)
      ≤ (2 : ℝ) ^ r * (r ! : ℝ) * 2 := hle
    _ = (2 : ℝ) ^ (r + 1) * (r ! : ℝ) := by rw [pow_succ]; ring

/-- For `k : ℕ`, `∫ x, totalScore x ∂(cubeProb k) = 0`. -/
private lemma integral_totalScore_cubeProb (k : ℕ) :
    (∫ x, totalScore x ∂(cubeProb k)) = 0 := by
  unfold totalScore
  rw [integral_finset_sum_local Finset.univ (fun j x => coordScore j x)]
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hjj : cov (unif (cube k)) j j = 1 / 3 := by
      rw [CubeTV.cov_cube k]; simp [Matrix.one_apply]
    unfold cov at hjj; simp only [Matrix.of_apply] at hjj
    have hfun : (fun y : Space k => y j * y j * unif (cube k) y) =
        (cube k).indicator (fun y => (y j) ^ 2 * (vol (cube k))⁻¹) := by
      ext y; by_cases hy : y ∈ cube k <;> simp [unif, hy, sq]
    rw [hfun, integral_indicator (Witnesses.cube_symmBody k).compact.isClosed.measurableSet,
      integral_mul_const, Witnesses.vol_cube] at hjj
    unfold cubeProb coordScore
    have hint1 : IntegrableOn (fun x : Space k => 3 * (x j) ^ 2) (cube k) volume :=
      (by fun_prop : Continuous fun x : Space k => 3 * (x j) ^ 2).continuousOn.integrableOn_compact
        (Witnesses.cube_symmBody k).compact
    have hint2 : IntegrableOn (fun _ : Space k => (1 : ℝ)) (cube k) volume :=
      continuousOn_const.integrableOn_compact (Witnesses.cube_symmBody k).compact
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul,
      integral_sub hint1 hint2,
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_one,
      show volume.real (cube k) = (2 : ℝ) ^ k from Witnesses.vol_cube k]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2ne] at hjj ⊢; linarith
  · intro j _
    haveI := cubeProb_isProbabilityMeasure k
    refine Integrable.of_bound ((by unfold coordScore; fun_prop : Continuous (coordScore j)).aestronglyMeasurable) 2 ?_
    filter_upwards [ae_cubeProb_mem k] with y hy
    simp only [Real.norm_eq_abs, coordScore]
    have h1 : |y j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hy) j (mem_univ j))
    have h2 : (y j) ^ 2 ≤ 1 := by nlinarith [sq_abs (y j), abs_nonneg (y j)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y j)]

set_option maxHeartbeats 600000 in
/-- **Section 14, One-block conditional inequality (`eq:blockfirst`).** -/
theorem one_block_conditional_bound (hL : Inputs.Goel278D_Local) :
    ∀ (r : ℕ), 1 ≤ r → ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ), 1 ≤ k → k ≤ r → ∀ (f : Space k → ℝ),
        Measurable f →
        (∀ x ∈ cube k, 0 ≤ f x ∧ f x ≤ 1) →
        (∀ x ∈ cube k, f (-x) = f x) →
        (∀ x ∈ cube k, ∀ y ∈ cube k, ∀ t : ℝ, 0 < t → t < 1 →
          f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
        let g : Space k → ℝ := fun x => 1 - f x
        let α : ℝ := ∫ x, g x ∂(cubeProb k)
        c * (1 - α) * (∫ x, |g x - α| ∂(cubeProb k)) ≤
          ∫ x, totalScore x * g x ∂(cubeProb k) := by
  intro r hr
  obtain ⟨c_f, hc_f0, hfin⟩ := BlockFinite.lem_finite_trace hL r hr
  let C_r : ℝ := 1 + (16 : ℝ) ^ r * ((2 : ℝ) ^ (r + 1) * (r ! : ℝ))
  have hCr_pos : 0 < C_r := by positivity
  let c₁ : ℝ := c_f * (3 / 8) * (((1 / 16 : ℝ) ^ r / 2) ^ 2)
  let c₂ : ℝ := c_f * (3 / 32) / C_r ^ 2
  refine ⟨min c₁ c₂, lt_min (by positivity) (by positivity), fun k hk1 hkr f hfm hfbd hfev hflc => ?_⟩
  intro g α
  haveI := cubeProb_isProbabilityMeasure k
  have h0Q : (0 : Space k) ∈ cube k := by
    rw [Witnesses.cube_eq_pi]; intro j _; simp
  have hf_le_f0 : ∀ x ∈ cube k, f x ≤ f 0 := by
    intro x hx
    have hnx : -x ∈ cube k := (Witnesses.cube_symmBody k).symm x hx
    have hmid : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • (-x) = 0 := by ext j; simp; ring
    have hlc := hflc x hx (-x) hnx (1 / 2) (by norm_num) (by norm_num)
    rw [hmid, hfev x hx] at hlc
    rcases eq_or_lt_of_le (hfbd x hx).1 with h0 | hp
    · rw [← h0]; exact (hfbd 0 h0Q).1
    · rwa [← Real.rpow_add hp, show (1 - (1 / 2 : ℝ)) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hlc
  have hint_f : Integrable f (cubeProb k) :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (by
      filter_upwards [ae_cubeProb_mem k] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hfbd x hx).1]; exact (hfbd x hx).2)
  have hint_g : Integrable g (cubeProb k) := (integrable_const 1).sub hint_f
  have htot_cont : Continuous (totalScore (n := k)) := by unfold totalScore coordScore; fun_prop
  have htot_bd : ∀ x ∈ cube k, |totalScore x| ≤ 2 * (k : ℝ) := by
    intro x hx; unfold totalScore
    calc |∑ i : Fin k, coordScore i x| ≤ ∑ i : Fin k, |coordScore i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
          have hx1 : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hx) i (mem_univ i))
          have hx2 : (x i) ^ 2 ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
          unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i)]
      _ = 2 * (k : ℝ) := by simp [mul_comm]
  have hint_tot : Integrable totalScore (cubeProb k) :=
    Integrable.of_bound htot_cont.aestronglyMeasurable (2 * (k : ℝ))
      ((ae_cubeProb_mem k).mono fun x hx => by simpa [Real.norm_eq_abs] using htot_bd x hx)
  let b : ℝ := 1 - f 0
  let v : Space k → ℝ := fun x => f 0 - f x
  let m : ℝ := ∫ x, v x ∂(cubeProb k)
  have hv_bd : ∀ x ∈ cube k, 0 ≤ v x ∧ v x ≤ f 0 := fun x hx =>
    ⟨sub_nonneg.mpr (hf_le_f0 x hx), by dsimp only [v]; linarith [(hfbd x hx).1]⟩
  have hint_v : Integrable v (cubeProb k) := (integrable_const (f 0)).sub hint_f
  have hm_eq : m = α - b := by
    have hv_fun : v = fun x => g x - b := by ext x; dsimp only [v, g, b]; ring
    rw [show m = ∫ x, v x ∂(cubeProb k) from rfl, hv_fun, integral_sub hint_g (integrable_const b)]
    simp [α]
  have h1α_eq : 1 - α = f 0 - m := by linarith [hm_eq]
  have h1α_nn : 0 ≤ 1 - α := by
    have : α = 1 - ∫ x, f x ∂(cubeProb k) := by
      change (∫ x, (1 - f x) ∂cubeProb k) = _; rw [integral_sub (integrable_const 1) hint_f]; simp
    have hf_int_nn : 0 ≤ ∫ x, f x ∂(cubeProb k) :=
      integral_nonneg_of_ae ((ae_cubeProb_mem k).mono fun x hx => (hfbd x hx).1)
    linarith
  have hm_nn : 0 ≤ m := integral_nonneg_of_ae ((ae_cubeProb_mem k).mono fun x hx => (hv_bd x hx).1)
  have hf0_nn : 0 ≤ f 0 := (hfbd 0 h0Q).1
  have hf0_le1 : f 0 ≤ 1 := (hfbd 0 h0Q).2
  -- Level sets St t = {x ∈ cube k | v x ≤ t}, missing fraction Ht t = missingFrac (St t)
  let St : ℝ → Set (Space k) := fun t => {x ∈ cube k | v x ≤ t}
  let Ht : ℝ → ℝ := fun t => missingFrac (St t)
  have hSt_sub : ∀ t, St t ⊆ cube k := fun _ _ hx => hx.1
  have hSt_meas : ∀ t, MeasurableSet (St t) := fun t =>
    (Witnesses.cube_symmBody k).compact.isClosed.measurableSet.inter
      (measurableSet_le (measurable_const.sub hfm) measurable_const)
  have hSt_even : ∀ t, ∀ x ∈ St t, -x ∈ St t := fun t x hx =>
    ⟨(Witnesses.cube_symmBody k).symm x hx.1, by simp only [v, hfev x hx.1]; exact hx.2⟩
  have hSt_conv : ∀ t, Convex ℝ (St t) := by
    intro t x hx y hy a b' ha hb' hab
    refine ⟨(Witnesses.cube_symmBody k).convex hx.1 hy.1 ha hb' hab, ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b' = 1 := by linarith
      simpa [hb1] using hy.2
    rcases eq_or_lt_of_le hb' with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hx.2
    have hb_lt1 : b' < 1 := by linarith
    have ha_eq : a = 1 - b' := by linarith
    rw [ha_eq]
    have hlc := hflc x hx.1 y hy.1 b' hb_pos hb_lt1
    have hfx_ge : f 0 - t ≤ f x := by linarith [hx.2]
    have hfy_ge : f 0 - t ≤ f y := by linarith [hy.2]
    dsimp only [v]
    rcases le_total (f 0 - t) 0 with hneg | hnn
    · have hmem_conv : (1 - b') • x + b' • y ∈ cube k :=
        (Witnesses.cube_symmBody k).convex hx.1 hy.1 (by linarith) hb_pos.le (by ring)
      linarith [(hfbd _ hmem_conv).1]
    · have hlow : f 0 - t ≤ f x ^ (1 - b') * f y ^ b' := by
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · rw [← h0]; exact mul_nonneg (Real.rpow_nonneg (hfbd x hx.1).1 _) (Real.rpow_nonneg (hfbd y hy.1).1 _)
        · calc f 0 - t = (f 0 - t) ^ (1 - b') * (f 0 - t) ^ b' := by rw [← Real.rpow_add hpos]; simp
            _ ≤ f x ^ (1 - b') * f y ^ b' :=
                mul_le_mul (Real.rpow_le_rpow hnn hfx_ge (by linarith))
                  (Real.rpow_le_rpow hnn hfy_ge hb_pos.le)
                  (Real.rpow_nonneg hnn _) (Real.rpow_nonneg (hfbd x hx.1).1 _)
      linarith
  have hHt_bd : ∀ t, 0 ≤ Ht t ∧ Ht t ≤ 1 := by
    intro t
    have h1 : 0 ≤ volFrac (St t) := div_nonneg ENNReal.toReal_nonneg (by positivity)
    have h2 : volFrac (St t) ≤ 1 := by
      rw [volFrac, div_le_one (by positivity)]
      have hvol_le : vol (St t) ≤ vol (cube k) :=
        ENNReal.toReal_mono (Witnesses.cube_symmBody k).compact.measure_lt_top.ne
          (measure_mono (μ := volume) (hSt_sub t))
      rwa [Witnesses.vol_cube] at hvol_le
    exact ⟨by simp [Ht, missingFrac]; linarith, by simp [Ht, missingFrac]; linarith⟩
  have hHt_eq_prob : ∀ t, Ht t = (cubeProb k).real (St t)ᶜ := by
    intro t
    have hcompl : (cubeProb k).real (St t)ᶜ = 1 - (cubeProb k).real (St t) := by
      have := measureReal_compl (μ := cubeProb k) (hSt_meas t)
      simpa using this
    dsimp only [Ht]
    rw [hcompl, missingFrac, volFrac, vol]
    congr 1
    unfold cubeProb
    rw [Measure.real, Measure.real, smul_apply, Measure.restrict_apply (hSt_meas t),
      inter_eq_left.mpr (hSt_sub t), smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]
  -- Apply BlockFinite.lem_finite_trace to closure (St t) for every t!
  have htrace_St : ∀ t, c_f * (1 - Ht t) ^ 2 * Ht t ≤ missingTrace (St t) := by
    intro t
    have hcl_sub : closure (St t) ⊆ cube k :=
      (Witnesses.cube_symmBody k).compact.isClosed.closure_subset_iff.mpr (hSt_sub t)
    have hcl_comp : IsCompact (closure (St t)) :=
      IsCompact.of_isClosed_subset (Witnesses.cube_symmBody k).compact isClosed_closure hcl_sub
    have hcl_conv : Convex ℝ (closure (St t)) := (hSt_conv t).closure
    have hcl_even : ∀ x ∈ closure (St t), -x ∈ closure (St t) := by
      intro x hx
      have hpre : closure (St t) ⊆ Neg.neg ⁻¹' closure (St t) :=
        (isClosed_closure.preimage continuous_neg).closure_subset_iff.mpr
          fun y hy => subset_closure (hSt_even t y hy)
      exact hpre hx
    have hdiff_null : volume (closure (St t) \ St t) = 0 :=
      measure_mono_null (fun x hx => show x ∈ frontier (St t) from ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩)
        ((hSt_conv t).addHaar_frontier volume)
    have hae_cl : (St t : Set (Space k)) =ᵐ[volume] closure (St t) := by
      rw [ae_eq_set]
      have hemp : St t \ closure (St t) = ∅ := by
        ext x; simp only [mem_diff, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩; exact h2 (subset_closure h1)
      exact ⟨by rw [hemp, measure_empty], hdiff_null⟩
    have hvol_eq : vol (closure (St t)) = vol (St t) := by
      unfold vol; rw [Measure.real, Measure.real, measure_congr hae_cl.symm]
    have htr_eq : missingTrace (closure (St t)) = missingTrace (St t) := by
      have hae_cp : (St t : Set (Space k)) =ᵐ[cubeProb k] closure (St t) := by
        rw [ae_eq_set] at hae_cl ⊢; unfold cubeProb
        refine ⟨?_, ?_⟩
        · rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody k).compact.isClosed.measurableSet,
            measure_mono_null inter_subset_left hae_cl.1, smul_zero]
        · rw [smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody k).compact.isClosed.measurableSet,
            measure_mono_null inter_subset_left hae_cl.2, smul_zero]
      unfold missingTrace missingTraceCoord
      refine Finset.sum_congr rfl fun j _ => ?_
      refine integral_congr_ae (hae_cp.mono fun x hx => ?_)
      by_cases h : x ∈ St t <;> simp [h, hx.symm]
    rw [← htr_eq]
    have hvf_eq : volFrac (closure (St t)) = 1 - Ht t := by
      simp only [Ht, missingFrac, volFrac, hvol_eq]; ring
    have hmf_eq : missingFrac (closure (St t)) = Ht t := by
      simp only [Ht, missingFrac, volFrac, hvol_eq]
    by_cases hvol0 : vol (closure (St t)) = 0
    · have h1H0 : 1 - Ht t = 0 := by rw [← hvf_eq, volFrac, hvol0, zero_div]
      rw [h1H0, zero_pow (by omega : 2 ≠ 0), mul_zero, zero_mul]
      have hv0 : volume (closure (St t)) = 0 := by
        have hlt : volume (closure (St t)) ≠ ⊤ := hcl_comp.measure_lt_top.ne
        change (volume (closure (St t))).toReal = 0 at hvol0
        rw [ENNReal.toReal_eq_zero_iff] at hvol0
        exact hvol0.resolve_right hlt
      have hae_null : ∀ᵐ x ∂(cubeProb k), x ∉ closure (St t) := by
        rw [ae_iff]; unfold cubeProb
        rw [Measure.smul_apply, Measure.restrict_apply' (Witnesses.cube_symmBody k).compact.isClosed.measurableSet]
        have hsub : {x : Space k | ¬ x ∉ closure (St t)} ∩ cube k ⊆ closure (St t) := fun x hx => by
          simpa using hx.1
        rw [measure_mono_null hsub hv0, smul_zero]
      have htr0 : missingTrace (closure (St t)) = 0 := by
        unfold missingTrace missingTraceCoord
        have hsum : (∑ i : Fin k, ∫ x, (closure (St t))ᶜ.indicator (coordScore i) x ∂(cubeProb k)) =
            ∑ i : Fin k, ∫ x, coordScore i x ∂(cubeProb k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact integral_congr_ae (hae_null.mono fun x hx => indicator_of_mem hx _)
        rw [hsum, ← integral_finset_sum_local Finset.univ (fun j x => coordScore j x)]
        · exact integral_totalScore_cubeProb k
        · intro j _
          refine Integrable.of_bound ((by unfold coordScore; fun_prop : Continuous (coordScore j)).aestronglyMeasurable) 2 ?_
          filter_upwards [ae_cubeProb_mem k] with y hy
          simp only [Real.norm_eq_abs, coordScore]
          have h1 : |y j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hy) j (mem_univ j))
          have h2 : (y j) ^ 2 ≤ 1 := by nlinarith [sq_abs (y j), abs_nonneg (y j)]
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y j)]
      rw [htr0]
    · have hvol_pos : 0 < vol (closure (St t)) := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol0)
      have hbody := symmBody_of_compact_convex_even_vol_pos hcl_comp hcl_conv hcl_even hvol_pos
      have := hfin k hk1 hkr (closure (St t)) hbody hcl_sub
      rwa [hvf_eq, hmf_eq] at this
  -- Layer-cake identity on Ioo 0 (f 0) via Fubini on cubeProb k × volume.restrict (Ioo 0 (f 0))!
  have hlayer : ∀ (w : Space k → ℝ), Measurable w → (∃ Mw, ∀ x ∈ cube k, |w x| ≤ Mw) →
      IntegrableOn (fun t => ∫ x, (St t)ᶜ.indicator w x ∂(cubeProb k)) (Ioo (0 : ℝ) (f 0)) volume ∧
      (∫ x, w x * v x ∂(cubeProb k)) =
        ∫ t in Ioo (0 : ℝ) (f 0), ∫ x, (St t)ᶜ.indicator w x ∂(cubeProb k) := by
    intro w hwm ⟨Mw, hMw⟩
    let μ_t : Measure ℝ := volume.restrict (Ioo (0 : ℝ) (f 0))
    haveI : IsFiniteMeasure μ_t := ⟨by simp [μ_t, Real.volume_Ioo]⟩
    let Φ : Space k × ℝ → ℝ := fun p => if p.2 < v p.1 then (cube k).indicator w p.1 else 0
    have hΦ_meas : Measurable Φ :=
      Measurable.ite (measurableSet_lt measurable_snd (measurable_const.sub (hfm.comp measurable_fst)))
        ((hwm.indicator (Witnesses.cube_symmBody k).compact.isClosed.measurableSet).comp measurable_fst)
        measurable_const
    have hΦ_int : Integrable Φ ((cubeProb k).prod μ_t) := by
      refine Integrable.of_bound hΦ_meas.aestronglyMeasurable (max Mw 0) (Eventually.of_forall fun p => ?_)
      dsimp only [Φ]; split_ifs
      · by_cases hx : p.1 ∈ cube k
        · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact le_trans (hMw p.1 hx) (le_max_left _ _)
        · rw [indicator_of_notMem hx]; simp
      · simp
    have hFub_symm := integral_prod_symm Φ hΦ_int
    have hFub_direct := integral_prod Φ hΦ_int
    have hinner_t : ∀ x ∈ cube k, (∫ t : ℝ, Φ (x, t) ∂μ_t) = w x * v x := by
      intro x hx
      have hfun : (fun t : ℝ => Φ (x, t)) = (Iio (v x)).indicator (fun _ => w x) := by
        ext t; dsimp only [Φ]; by_cases hlt : t < v x <;> simp [hlt, hx]
      rw [hfun, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
      congr 1
      have hinter : Iio (v x) ∩ Ioo (0 : ℝ) (f 0) = Ioo (0 : ℝ) (v x) := by
        ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_lt_of_le h2 (hv_bd x hx).2⟩⟩
      rw [Measure.real, Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [(hv_bd x hx).1])]
      ring
    have hinner_x : ∀ t : ℝ, (∫ x : Space k, Φ (x, t) ∂(cubeProb k)) =
        ∫ x, (St t)ᶜ.indicator w x ∂(cubeProb k) := by
      intro t
      refine integral_congr_ae ((ae_cubeProb_mem k).mono fun x hx => ?_)
      dsimp only [Φ]
      by_cases hlt : t < v x
      · have hnot : x ∉ St t := fun h => not_le_of_gt hlt h.2
        simp [hlt, hx, hnot]
      · have hmem : x ∈ St t := ⟨hx, not_lt.mp hlt⟩
        simp [hlt, hmem]
    have hI_int : IntegrableOn (fun t => ∫ x, (St t)ᶜ.indicator w x ∂(cubeProb k)) (Ioo (0 : ℝ) (f 0)) volume :=
      hΦ_int.integral_prod_right.congr (Eventually.of_forall hinner_x)
    refine ⟨hI_int, ?_⟩
    have h1 : (∫ x, w x * v x ∂(cubeProb k)) = ∫ x, ∫ t, Φ (x, t) ∂μ_t ∂(cubeProb k) :=
      integral_congr_ae ((ae_cubeProb_mem k).mono fun x hx => (hinner_t x hx).symm)
    rw [h1, ← hFub_direct, hFub_symm]
    exact integral_congr_ae (Eventually.of_forall hinner_x)
  -- Layer cake for m = ∫ Ht and S = ∫ missingTrace (St t)!
  obtain ⟨hHt_int, hm_layer⟩ := hlayer (fun _ => (1 : ℝ)) measurable_const ⟨1, fun _ _ => by norm_num⟩
  have hm_eq_intH : m = ∫ t in Ioo (0 : ℝ) (f 0), Ht t := by
    have h1 : (∫ x, (1 : ℝ) * v x ∂(cubeProb k)) = m := by simp [m]
    rw [← h1, hm_layer]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [hHt_eq_prob t, integral_indicator_const _ (hSt_meas t).compl, smul_eq_mul, mul_one]
  have hHt_int' : IntegrableOn Ht (Ioo (0 : ℝ) (f 0)) volume := by
    refine hHt_int.congr_fun (fun t _ => ?_) measurableSet_Ioo
    dsimp only
    rw [hHt_eq_prob t, integral_indicator_const _ (hSt_meas t).compl, smul_eq_mul, mul_one]
  obtain ⟨hTr_int, hS_layer⟩ := hlayer totalScore htot_cont.measurable ⟨2 * (k : ℝ), htot_bd⟩
  have hS_eq_v : (∫ x, totalScore x * g x ∂(cubeProb k)) = ∫ x, totalScore x * v x ∂(cubeProb k) := by
    have hrew : (fun x => totalScore x * g x) = fun x => totalScore x * v x + b * totalScore x := by
      ext x; dsimp only [v, g, b]; ring
    have hint_tv : Integrable (fun x => totalScore x * v x) (cubeProb k) :=
      Integrable.of_bound (htot_cont.aestronglyMeasurable.mul hint_v.aestronglyMeasurable) (2 * (k : ℝ))
        ((ae_cubeProb_mem k).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv_bd x hx).1]
          have h1 := htot_bd x hx
          have h2 : v x ≤ 1 := le_trans (hv_bd x hx).2 hf0_le1
          nlinarith [abs_nonneg (totalScore x), (hv_bd x hx).1])
    rw [hrew, integral_add hint_tv (hint_tot.const_mul b), integral_const_mul,
      integral_totalScore_cubeProb k, mul_zero, add_zero]
  have htr_fn_eq : ∀ t, (∫ x, (St t)ᶜ.indicator totalScore x ∂(cubeProb k)) = missingTrace (St t) := by
    intro t
    have hfun : (St t)ᶜ.indicator totalScore = fun x => ∑ j : Fin k, (St t)ᶜ.indicator (coordScore j) x := by
      ext x; by_cases hx : x ∈ (St t)ᶜ <;> simp [hx, totalScore]
    rw [hfun, integral_finset_sum_local Finset.univ (fun j x => (St t)ᶜ.indicator (coordScore j) x)]
    · rfl
    · intro j _
      refine Integrable.of_bound
        (((by unfold coordScore; fun_prop : Continuous (coordScore j)).aestronglyMeasurable).indicator (hSt_meas t).compl)
        2 ((ae_cubeProb_mem k).mono fun x hx => ?_)
      by_cases hxS : x ∈ (St t)ᶜ
      · rw [indicator_of_mem hxS, Real.norm_eq_abs]
        have hx1 : |x j| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hx) j (mem_univ j))
        have hx2 : (x j) ^ 2 ≤ 1 := by nlinarith [sq_abs (x j), abs_nonneg (x j)]
        unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x j)]
      · rw [indicator_of_notMem hxS]; simp
  have hS_eq_intTr : (∫ x, totalScore x * g x ∂(cubeProb k)) =
      ∫ t in Ioo (0 : ℝ) (f 0), missingTrace (St t) := by
    rw [hS_eq_v, hS_layer]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ => htr_fn_eq t
  have hTr_int' : IntegrableOn (fun t => missingTrace (St t)) (Ioo (0 : ℝ) (f 0)) volume :=
    hTr_int.congr_fun (fun t _ => htr_fn_eq t) measurableSet_Ioo
  have hS_nn : 0 ≤ ∫ x, totalScore x * g x ∂(cubeProb k) := by
    rw [hS_eq_intTr]
    refine setIntegral_nonneg measurableSet_Ioo fun t _ => ?_
    have h1 := htrace_St t
    have h2 := hHt_bd t
    have hH0 : 0 ≤ Ht t := h2.1
    have : 0 ≤ c_f * (1 - Ht t) ^ 2 * Ht t := by positivity
    linarith
  -- Boundary cases: 1 - α = 0 or m = 0
  by_cases h1α0 : 1 - α = 0
  · rw [h1α0, mul_zero, zero_mul]; exact hS_nn
  by_cases hm0 : m = 0
  · -- Then v =ᵃᵉ 0 on cubeProb k, so g =ᵃᵉ b = α, so ∫ |g - α| = 0!
    have hv_ae0 : ∀ᵐ x ∂(cubeProb k), v x = 0 := by
      have hnn : 0 ≤ᵐ[cubeProb k] v := (ae_cubeProb_mem k).mono fun x hx => (hv_bd x hx).1
      exact (integral_eq_zero_iff_of_nonneg_ae hnn hint_v).mp hm0
    have hg_ae : ∀ᵐ x ∂(cubeProb k), |g x - α| = 0 :=
      hv_ae0.mono fun x hx => by
        have hba : b = α := by linarith [hm_eq, hm0]
        have hgx : g x - α = v x := by dsimp only [v, g, b] at hba ⊢; linarith
        rw [hgx, hx, abs_zero]
    rw [integral_congr_ae hg_ae, integral_zero, mul_zero]; exact hS_nn
  have h1α_pos : 0 < 1 - α := lt_of_le_of_ne h1α_nn (Ne.symm h1α0)
  have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
  have hf0_pos : 0 < f 0 := by linarith [h1α_eq]
  -- Helper: given a lower bound β ≥ 0 with β ≤ 1 - Ht t for all t ∈ [m / 4, f 0],
  -- deduce c_f * β ^ 2 * (3 / 4 * m) ≤ ∫ totalScore * g!
  have hlower_from_tail : ∀ β : ℝ, 0 ≤ β → (∀ t ∈ Ioo (m / 4) (f 0), β ≤ 1 - Ht t) →
      c_f * β ^ 2 * (3 / 4 * m) ≤ ∫ x, totalScore x * g x ∂(cubeProb k) := by
    intro β hβ0 hβ_tail
    have hm4_lt : m / 4 < f 0 := by linarith [h1α_eq]
    have hsub : Ioo (m / 4) (f 0) ⊆ Ioo (0 : ℝ) (f 0) := fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have htr_nn : ∀ t ∈ Ioo (0 : ℝ) (f 0), 0 ≤ missingTrace (St t) := fun t _ => by
      have h1 := htrace_St t
      have hH0 : 0 ≤ Ht t := (hHt_bd t).1
      have h0 : 0 ≤ c_f * (1 - Ht t) ^ 2 * Ht t := by positivity
      linarith
    have hS_ge_sub : (∫ t in Ioo (m / 4) (f 0), missingTrace (St t)) ≤
        ∫ x, totalScore x * g x ∂(cubeProb k) := by
      rw [hS_eq_intTr]
      exact setIntegral_mono_set hTr_int' (ae_restrict_of_forall_mem measurableSet_Ioo htr_nn)
        (Eventually.of_forall hsub)
    have hlow_int : (∫ t in Ioo (m / 4) (f 0), (c_f * β ^ 2) * Ht t) ≤
        ∫ t in Ioo (m / 4) (f 0), missingTrace (St t) := by
      refine setIntegral_mono_on ((hHt_int'.mono_set hsub).const_mul (c_f * β ^ 2))
        (hTr_int'.mono_set hsub) measurableSet_Ioo fun t ht => ?_
      have h1 := htrace_St t
      have h2 := hβ_tail t ht
      have h3 : β ^ 2 ≤ (1 - Ht t) ^ 2 := by nlinarith
      have h4 := (hHt_bd t).1
      have h5 : c_f * β ^ 2 * Ht t ≤ c_f * (1 - Ht t) ^ 2 * Ht t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc_f0.le) h4
      linarith
    have hint_H_tail : 3 / 4 * m ≤ ∫ t in Ioo (m / 4) (f 0), Ht t := by
      have hsplit : (∫ t in Ioo (0 : ℝ) (f 0), Ht t) =
          (∫ t in Ioo (0 : ℝ) (m / 4), Ht t) + ∫ t in Ioo (m / 4) (f 0), Ht t := by
        have hdisj : Disjoint (Ioo (0 : ℝ) (m / 4)) (Ioo (m / 4) (f 0)) :=
          Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_gt h1.2 h2.1
        have hunion_ae : (Ioo (0 : ℝ) (m / 4) ∪ Ioo (m / 4) (f 0) : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) (f 0) := by
          rw [ae_eq_set]
          have h1 : (Ioo (0 : ℝ) (m / 4) ∪ Ioo (m / 4) (f 0)) \ Ioo (0 : ℝ) (f 0) = ∅ := by
            ext t; simp only [mem_diff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false]
            rintro ⟨h | h, hnot⟩
            · exact hnot ⟨h.1, lt_trans h.2 hm4_lt⟩
            · exact hnot ⟨lt_trans (by linarith) h.1, h.2⟩
          have h2 : Ioo (0 : ℝ) (f 0) \ (Ioo (0 : ℝ) (m / 4) ∪ Ioo (m / 4) (f 0)) ⊆ {m / 4} := by
            intro t ⟨ht, hnot⟩
            simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
            exact le_antisymm (hnot.2.resolve_right (not_le.mpr ht.2)) (hnot.1.resolve_left (not_le.mpr ht.1))
          exact ⟨by rw [h1, measure_empty], measure_mono_null h2 (Set.Finite.measure_zero (Set.finite_singleton (m / 4)) volume)⟩
        rw [← setIntegral_congr_set hunion_ae,
          setIntegral_union hdisj measurableSet_Ioo
            (hHt_int'.mono_set (fun t ht => ⟨ht.1, lt_trans ht.2 hm4_lt⟩))
            (hHt_int'.mono_set hsub)]
      have hhead_le : (∫ t in Ioo (0 : ℝ) (m / 4), Ht t) ≤ m / 4 := by
        calc ∫ t in Ioo (0 : ℝ) (m / 4), Ht t
            ≤ ∫ _t in Ioo (0 : ℝ) (m / 4), (1 : ℝ) :=
              setIntegral_mono_on (hHt_int'.mono_set (fun t ht => ⟨ht.1, lt_trans ht.2 hm4_lt⟩))
                (integrableOn_const (hs := by simp)) measurableSet_Ioo fun t _ => (hHt_bd t).2
          _ = m / 4 := by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith)]; ring
      linarith [hm_eq_intH, hsplit, hhead_le]
    rw [integral_const_mul] at hlow_int
    have hmul : (c_f * β ^ 2) * (3 / 4 * m) ≤ (c_f * β ^ 2) * ∫ t in Ioo (m / 4) (f 0), Ht t :=
      mul_le_mul_of_nonneg_left hint_H_tail (by positivity)
    linarith
  -- Helper: contraction of a measurable subset A ⊆ cube k by s ∈ (0, 1] has volFrac (s • A) = s^k * volFrac A!
  have hcontract_vol : ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ (A : Set (Space k)), A ⊆ cube k →
      s ^ k * volFrac A = volFrac ((fun x : Space k => s • x) '' A) := by
    intro s hs0 _ A _
    unfold volFrac vol
    have hsmul : ((fun x : Space k => s • x) '' A) = s • A := rfl
    rw [hsmul, Measure.real, Measure.real, Measure.addHaar_smul, Module.finrank_fin_fun,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (pow_pos hs0 k)]
    ring
  -- Split into Case 1 (m ≤ f 0 / 4) and Case 2 (m > f 0 / 4)!
  by_cases hcase1 : m ≤ f 0 / 4
  · -- Case 1: Markov gives volFrac (St (2 * m)) ≥ 1 / 2; contract by 1/16 into St (m / 4)!
    have hmarkov : (1 / 2 : ℝ) ≤ 1 - Ht (2 * m) := by
      -- ∫ v ≥ 2 * m * Ht (2 * m)
      have hge : (∫ x, (St (2 * m))ᶜ.indicator (fun _ => 2 * m) x ∂(cubeProb k)) ≤ m := by
        refine integral_mono_ae
          ((integrable_const (2 * m)).indicator (hSt_meas (2 * m)).compl) hint_v
          ((ae_cubeProb_mem k).mono fun x hx => ?_)
        by_cases hxS : x ∈ St (2 * m)
        · simp [hxS, (hv_bd x hx).1]
        · have hnot : x ∈ (St (2 * m))ᶜ := hxS
          rw [indicator_of_mem hnot]
          by_contra hlt; push_neg at hlt
          exact hxS ⟨hx, hlt.le⟩
      rw [integral_indicator_const _ (hSt_meas (2 * m)).compl, smul_eq_mul, ← hHt_eq_prob (2 * m)] at hge
      nlinarith
    have hsub_contr : ((fun x : Space k => (1 / 16 : ℝ) • x) '' St (2 * m)) ⊆ St (m / 4) := by
      rintro _ ⟨x, hx, rfl⟩
      have hx_conv : (1 / 16 : ℝ) • x = (1 - (1 / 16 : ℝ)) • (0 : Space k) + (1 / 16 : ℝ) • x := by
        ext j; simp
      refine ⟨by dsimp only; rw [hx_conv]; exact (Witnesses.cube_symmBody k).convex h0Q hx.1 (by norm_num) (by norm_num) (by norm_num), ?_⟩
      have hlc := hflc 0 h0Q x hx.1 (1 / 16) (by norm_num) (by norm_num)
      rw [← hx_conv] at hlc
      have hu0 : 0 ≤ 2 * m / f 0 := div_nonneg (by linarith) hf0_pos.le
      have hu1 : 2 * m / f 0 ≤ 1 / 2 := (div_le_iff₀ hf0_pos).mpr (by linarith)
      have hfx_ge : f 0 * (1 - 2 * m / f 0) ≤ f x := by
        have : f 0 * (1 - 2 * m / f 0) = f 0 - 2 * m := by field_simp [hf0_pos.ne']
        rw [this]; linarith [hx.2]
      have hpow16 : 1 - (2 * m / f 0) / 8 ≤ (1 - 2 * m / f 0) ^ ((1 : ℝ) / 16) := by
        have h16 := one_sub_div8_pow16_le hu0 hu1
        have hr := Real.rpow_le_rpow (pow_nonneg (by linarith) 16) h16 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show ((16 : ℕ) : ℝ) * (1 / 16) = 1 by norm_num,
          Real.rpow_one] at hr
        exact hr
      have hf_low : f 0 - m / 4 ≤ f ((1 / 16 : ℝ) • x) := by
        calc f 0 - m / 4 = f 0 * (1 - (2 * m / f 0) / 8) := by field_simp [hf0_pos.ne']; ring
          _ ≤ f 0 * (1 - 2 * m / f 0) ^ ((1 : ℝ) / 16) := mul_le_mul_of_nonneg_left hpow16 hf0_pos.le
          _ = f 0 ^ (1 - (1 / 16 : ℝ)) * (f 0 * (1 - 2 * m / f 0)) ^ ((1 : ℝ) / 16) := by
              rw [Real.mul_rpow hf0_pos.le (by linarith), ← mul_assoc, ← Real.rpow_add hf0_pos]; norm_num
          _ ≤ f 0 ^ (1 - (1 / 16 : ℝ)) * f x ^ ((1 : ℝ) / 16) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by nlinarith) hfx_ge (by norm_num))
                (Real.rpow_nonneg hf0_pos.le _)
          _ ≤ f ((1 / 16 : ℝ) • x) := hlc
      dsimp only [v]; linarith
    have htail : ∀ t ∈ Ioo (m / 4) (f 0), (1 / 16 : ℝ) ^ r / 2 ≤ 1 - Ht t := by
      intro t ht
      have h1 : volFrac (St (2 * m)) = 1 - Ht (2 * m) := by simp [Ht, missingFrac]
      have h2 : volFrac (St t) = 1 - Ht t := by simp [Ht, missingFrac]
      have h3 : (1 / 16 : ℝ) ^ r ≤ (1 / 16 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkr
      have h4 : volFrac ((fun x : Space k => (1 / 16 : ℝ) • x) '' St (2 * m)) ≤ volFrac (St t) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hfin_St : volume (St t) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (μ := volume) (hSt_sub t)) (Witnesses.cube_symmBody k).compact.measure_lt_top).ne
        exact ENNReal.toReal_mono hfin_St
          (measure_mono (μ := volume) (Subset.trans hsub_contr fun x hx => ⟨hx.1, le_trans hx.2 ht.1.le⟩))
      rw [← hcontract_vol (1 / 16) (by norm_num) (by norm_num) (St (2 * m)) (hSt_sub _), h1, h2] at h4
      have hmul : (1 / 16 : ℝ) ^ r * (1 / 2) ≤ (1 / 16 : ℝ) ^ k * (1 - Ht (2 * m)) :=
        mul_le_mul h3 hmarkov (by norm_num) (by positivity)
      linarith
    have hS_lb := hlower_from_tail ((1 / 16 : ℝ) ^ r / 2) (by positivity) htail
    have hL1_le : (∫ x, |g x - α| ∂(cubeProb k)) ≤ 2 * m := by
      have hrew : (fun x => |g x - α|) = fun x => |v x - m| := by
        ext x; dsimp only [v, g, b]; congr 1; linarith [hm_eq]
      rw [hrew]
      calc ∫ x, |v x - m| ∂(cubeProb k)
          ≤ ∫ x, (v x + m) ∂(cubeProb k) :=
            integral_mono_ae (hint_v.sub (integrable_const m)).abs (hint_v.add (integrable_const m))
              ((ae_cubeProb_mem k).mono fun x hx => by
                rw [abs_le]; constructor <;> linarith [(hv_bd x hx).1])
        _ = 2 * m := by rw [integral_add hint_v (integrable_const m)]; simp [m]; ring
    have h1α_le1 : 1 - α ≤ 1 := by linarith [h1α_eq, hf0_le1]
    have hc_le : min c₁ c₂ ≤ c₁ := min_le_left _ _
    have hL1_nn : 0 ≤ ∫ x, |g x - α| ∂(cubeProb k) := integral_nonneg fun _ => abs_nonneg _
    have hprod : min c₁ c₂ * (1 - α) * (∫ x, |g x - α| ∂(cubeProb k)) ≤ c₁ * 1 * (2 * m) := by
      calc min c₁ c₂ * (1 - α) * (∫ x, |g x - α| ∂(cubeProb k))
          ≤ c₁ * 1 * (∫ x, |g x - α| ∂(cubeProb k)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hc_le h1α_le1 h1α_nn (by positivity)) hL1_nn
        _ ≤ c₁ * 1 * (2 * m) := mul_le_mul_of_nonneg_left hL1_le (by positivity)
    have hc1_eq : c₁ * 1 * (2 * m) = c_f * ((1 / 16 : ℝ) ^ r / 2) ^ 2 * (3 / 4 * m) := by
      dsimp only [c₁]; ring
    linarith
  · -- Case 2: m > f 0 / 4!
    push Not at hcase1
    let Py : ℝ → ℝ := fun y => volFrac {x ∈ cube k | f 0 * Real.exp (-y) ≤ f x}
    have hPy_sub : ∀ y, {x ∈ cube k | f 0 * Real.exp (-y) ≤ f x} ⊆ cube k := fun _ _ hx => hx.1
    have hPy_meas : ∀ y, MeasurableSet {x ∈ cube k | f 0 * Real.exp (-y) ≤ f x} := fun y =>
      (Witnesses.cube_symmBody k).compact.isClosed.measurableSet.inter (measurableSet_le measurable_const hfm)
    have hPy_mono : Monotone Py := by
      intro y₁ y₂ hy₁₂
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hfin_Py : volume {x ∈ cube k | f 0 * Real.exp (-y₂) ≤ f x} ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (μ := volume) (hPy_sub y₂)) (Witnesses.cube_symmBody k).compact.measure_lt_top).ne
      exact ENNReal.toReal_mono hfin_Py
        (measure_mono (μ := volume) fun x hx => ⟨hx.1, le_trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hy₁₂)) hf0_pos.le) hx.2⟩)
    -- Contraction bound: for y ≥ 1 / 16, Py y ≤ (16 * y)^r * Py (1 / 16)!
    have hPy_bound : ∀ y : ℝ, 0 < y → Py y ≤ (1 + (16 : ℝ) ^ r * y ^ r) * Py (1 / 16) := by
      intro y hy0
      have hPy16_nn : 0 ≤ Py (1 / 16) := div_nonneg ENNReal.toReal_nonneg (by positivity)
      by_cases hy16 : y ≤ 1 / 16
      · have h1 := hPy_mono hy16
        have h2 : (1 : ℝ) ≤ 1 + (16 : ℝ) ^ r * y ^ r := by linarith [show (0 : ℝ) ≤ (16 : ℝ) ^ r * y ^ r by positivity]
        nlinarith
      · push Not at hy16
        set s : ℝ := 1 / (16 * y) with hs_def
        have hs0 : 0 < s := by positivity
        have hs1 : s ≤ 1 := by rw [hs_def, div_le_one (by positivity)]; linarith
        have hsub_y : ((fun x : Space k => s • x) '' {x ∈ cube k | f 0 * Real.exp (-y) ≤ f x}) ⊆
            {x ∈ cube k | f 0 * Real.exp (-(1 / 16 : ℝ)) ≤ f x} := by
          rintro _ ⟨x, hx, rfl⟩
          have hx_conv : s • x = (1 - s) • (0 : Space k) + s • x := by ext j; simp
          refine ⟨by dsimp only; rw [hx_conv]; exact (Witnesses.cube_symmBody k).convex h0Q hx.1 (by linarith) hs0.le (by ring), ?_⟩
          rcases eq_or_lt_of_le hs1 with hs_eq1 | hs_lt1
          · exfalso; rw [hs_def] at hs_eq1; have : 16 * y = 1 := by field_simp [(by positivity : 16 * y ≠ 0)] at hs_eq1; linarith
            linarith
          · have hlc := hflc 0 h0Q x hx.1 s hs0 hs_lt1
            rw [← hx_conv] at hlc
            calc f 0 * Real.exp (-(1 / 16 : ℝ))
                = f 0 ^ (1 - s) * (f 0 * Real.exp (-y)) ^ s := by
                  rw [Real.mul_rpow hf0_pos.le (Real.exp_pos _).le, ← mul_assoc, ← Real.rpow_add hf0_pos,
                    sub_add_cancel, Real.rpow_one, ← Real.exp_mul]
                  congr 2; rw [hs_def]; field_simp [hy0.ne']
              _ ≤ f 0 ^ (1 - s) * f x ^ s :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx.2 hs0.le)
                    (Real.rpow_nonneg hf0_pos.le _)
              _ ≤ f (s • x) := hlc
        have hvol_le : s ^ k * Py y ≤ Py (1 / 16) := by
          rw [hcontract_vol s hs0 hs1 _ (hPy_sub y)]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hfin_16 : volume {x ∈ cube k | f 0 * Real.exp (-(1 / 16 : ℝ)) ≤ f x} ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono (μ := volume) (hPy_sub (1 / 16))) (Witnesses.cube_symmBody k).compact.measure_lt_top).ne
          exact ENNReal.toReal_mono hfin_16 (measure_mono (μ := volume) hsub_y)
        have hs_inv : (16 * y) ^ k * s ^ k = 1 := by
          rw [← mul_pow, hs_def, mul_one_div_cancel (by positivity), one_pow]
        have hPy_le_k : Py y ≤ (16 * y) ^ k * Py (1 / 16) := by
          have := mul_le_mul_of_nonneg_left hvol_le (pow_nonneg (by positivity : (0 : ℝ) ≤ 16 * y) k)
          rwa [← mul_assoc, hs_inv, one_mul] at this
        have hkr_pow : (16 * y) ^ k ≤ (16 * y) ^ r :=
          pow_le_pow_right₀ (by linarith) hkr
        have hrew : (16 * y) ^ r = (16 : ℝ) ^ r * y ^ r := mul_pow 16 y r
        nlinarith
    -- Layer cake in y ∈ Ioi 0: (1 - α) / f 0 = ∫_{Ioi 0} exp (-y) * Py y dy!
    have hlayer_y : (1 - α) / f 0 = ∫ y in Ioi (0 : ℝ), Real.exp (-y) * Py y := by
      let μ_y : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
      let Ψ : Space k × ℝ → ℝ := fun p =>
        if f 0 * Real.exp (-p.2) ≤ f p.1 then (cube k).indicator (fun _ => Real.exp (-p.2)) p.1 else 0
      have hΨ_meas : Measurable Ψ :=
        Measurable.ite (measurableSet_le (measurable_const.mul (measurable_snd.neg.exp)) (hfm.comp measurable_fst))
          (((measurable_snd.neg.exp).indicator
            ((Witnesses.cube_symmBody k).compact.isClosed.measurableSet.preimage measurable_fst)) |> fun hm => by
            convert hm using 1; ext ⟨x, y⟩; by_cases hx : x ∈ cube k <;> simp [hx])
          measurable_const
      have hΨ_int : Integrable Ψ ((cubeProb k).prod μ_y) := by
        have hint_dom : Integrable (fun p : Space k × ℝ => Real.exp (-p.2)) ((cubeProb k).prod μ_y) := by
          have h1 : Integrable (fun _ : Space k => (1 : ℝ)) (cubeProb k) := integrable_const 1
          have h2 : Integrable (fun y : ℝ => Real.exp (-y)) μ_y := by
            have hrew : (fun y : ℝ => Real.exp (-y)) = fun y => Real.exp (-(1 : ℝ) * y) := by ext y; simp
            rw [hrew]; exact integrableOn_exp_mul_Ioi (by norm_num) 0
          simpa using h1.mul_prod h2
        refine Integrable.mono' hint_dom hΨ_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        dsimp only [Ψ]; split_ifs
        · by_cases hx : p.1 ∈ cube k
          · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          · rw [indicator_of_notMem hx]; simp [(Real.exp_pos _).le]
        · simp [(Real.exp_pos _).le]
      have hinner_x : ∀ x ∈ cube k, (∫ y : ℝ, Ψ (x, y) ∂μ_y) = f x / f 0 := by
        intro x hx
        rcases eq_or_lt_of_le (hfbd x hx).1 with hfx0 | hfx_pos
        · have hzero : ∀ y ∈ Ioi (0 : ℝ), Ψ (x, y) = 0 := fun y _ => by
            dsimp only [Ψ]; rw [if_neg (by rw [← hfx0]; linarith [mul_pos hf0_pos (Real.exp_pos (-y))])]
          rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, ← hfx0, zero_div]
        · set y0 := -Real.log (f x / f 0) with hy0_def
          have hy0_nn : 0 ≤ y0 := by
            rw [hy0_def, neg_nonneg]; exact Real.log_nonpos (div_nonneg hfx_pos.le hf0_pos.le) ((div_le_one hf0_pos).mpr (hf_le_f0 x hx))
          have hiff : ∀ y : ℝ, f 0 * Real.exp (-y) ≤ f x ↔ y0 ≤ y := by
            intro y
            rw [show f 0 * Real.exp (-y) ≤ f x ↔ Real.exp (-y) ≤ f x / f 0 by rw [le_div_iff₀' hf0_pos],
              ← Real.log_le_log_iff (Real.exp_pos _) (div_pos hfx_pos hf0_pos), Real.log_exp]
            rw [hy0_def]; constructor <;> intro h <;> linarith
          have hfun : (fun y : ℝ => Ψ (x, y)) = (Ici y0).indicator (fun y => Real.exp (-y)) := by
            ext y; dsimp only [Ψ]; by_cases hy : y0 ≤ y
            · rw [if_pos ((hiff y).mpr hy), indicator_of_mem hx, indicator_of_mem hy]
            · rw [if_neg (mt (hiff y).mp hy), indicator_of_notMem hy]
          rw [hfun, integral_indicator measurableSet_Ici]
          have hinter : Ici y0 ∩ Ioi (0 : ℝ) =ᵐ[volume] Ioi y0 := by
            rw [ae_eq_set]
            have h1 : (Ici y0 ∩ Ioi (0 : ℝ)) \ Ioi y0 ⊆ {y0} := fun y ⟨⟨h1, _⟩, h2⟩ =>
              le_antisymm (not_lt.mp h2) h1
            have h2 : Ioi y0 \ (Ici y0 ∩ Ioi (0 : ℝ)) = ∅ := by
              ext y; simp only [mem_diff, mem_Ioi, mem_inter_iff, mem_Ici, mem_empty_iff_false, iff_false]
              rintro ⟨h, hnot⟩; exact hnot ⟨h.le, lt_of_le_of_lt hy0_nn h⟩
            exact ⟨measure_mono_null h1 (Set.Finite.measure_zero (Set.finite_singleton y0) volume), by rw [h2, measure_empty]⟩
          rw [Measure.restrict_restrict measurableSet_Ici, setIntegral_congr_set hinter]
          have hrew : (fun y : ℝ => Real.exp (-y)) = fun y => Real.exp (-(1 : ℝ) * y) := by ext y; simp
          rw [hrew, integral_exp_mul_Ioi (by norm_num) y0]
          simp only [neg_mul, one_mul, neg_neg, hy0_def, Real.exp_log (div_pos hfx_pos hf0_pos)]
          ring
      have hinner_y : ∀ y : ℝ, (∫ x : Space k, Ψ (x, y) ∂(cubeProb k)) = Real.exp (-y) * Py y := by
        intro y
        have hae : (fun x : Space k => Ψ (x, y)) =ᵐ[cubeProb k]
            {x ∈ cube k | f 0 * Real.exp (-y) ≤ f x}.indicator (fun _ => Real.exp (-y)) :=
          (ae_cubeProb_mem k).mono fun x hx => by
            dsimp only [Ψ]; by_cases hle : f 0 * Real.exp (-y) ≤ f x <;> simp [hle, hx]
        rw [integral_congr_ae hae, integral_indicator_const _ (hPy_meas y), smul_eq_mul, mul_comm]
        congr 1
        unfold Py volFrac vol cubeProb
        rw [Measure.real, Measure.smul_apply, Measure.restrict_apply (hPy_meas y),
          inter_eq_left.mpr (hPy_sub y), smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv, mul_comm]
        rfl
      have h1 : (1 - α) / f 0 = ∫ x, f x / f 0 ∂(cubeProb k) := by
        rw [integral_div]
        have hα : α = 1 - ∫ x, f x ∂(cubeProb k) := by
          change (∫ x, (1 - f x) ∂cubeProb k) = _; rw [integral_sub (integrable_const 1) hint_f]; simp
        congr 1; linarith
      rw [h1, integral_congr_ae ((ae_cubeProb_mem k).mono fun x hx => (hinner_x x hx).symm),
        ← integral_prod Ψ hΨ_int, integral_prod_symm Ψ hΨ_int]
      exact integral_congr_ae (Eventually.of_forall hinner_y)
    -- Bound (1 - α) / f 0 ≤ C_r * Py (1 / 16)!
    have hPy16_lb : (1 - α) / (C_r * f 0) ≤ Py (1 / 16) := by
      have hint_exp1 : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi (0 : ℝ)) volume := by
        have hrew : (fun y : ℝ => Real.exp (-y)) = fun y => Real.exp (-(1 : ℝ) * y) := by ext y; simp
        rw [hrew]; exact integrableOn_exp_mul_Ioi (by norm_num) 0
      have hval_exp1 : (∫ y in Ioi (0 : ℝ), Real.exp (-y)) = 1 := by
        have hrew : (fun y : ℝ => Real.exp (-y)) = fun y => Real.exp (-(1 : ℝ) * y) := by ext y; simp
        rw [hrew, integral_exp_mul_Ioi (by norm_num) 0]; norm_num
      obtain ⟨hint_mom, hmom_le⟩ := exp_moment_le r
      have hPy_int : IntegrableOn (fun y => Real.exp (-y) * Py y) (Ioi (0 : ℝ)) volume := by
        -- Bounded by exp (-y) since 0 ≤ Py y ≤ 1!
        refine Integrable.mono' hint_exp1 ?_ ?_
        · -- Measurability via monotone Py!
          have hord : ∀ c : ℝ, MeasurableSet (Ioi (0 : ℝ) ∩ Py ⁻¹' Iic c) := fun c =>
            (⟨fun x hx y hy z hz => ⟨lt_of_lt_of_le hx.1 hz.1, le_trans (hPy_mono hz.2) hy.2⟩⟩ :
              OrdConnected (Ioi (0 : ℝ) ∩ Py ⁻¹' Iic c)).measurableSet
          have hmPy : Measurable ((Ioi (0 : ℝ)).indicator Py) := by
            refine measurable_of_Iic fun c => ?_
            have hpre : ((Ioi (0 : ℝ)).indicator Py) ⁻¹' Iic c =
                (Ioi (0 : ℝ) ∩ Py ⁻¹' Iic c) ∪ (if (0 : ℝ) ≤ c then (Ioi (0 : ℝ))ᶜ else ∅) := by
              ext y; by_cases hy : y ∈ Ioi (0 : ℝ)
              · by_cases hc : (0 : ℝ) ≤ c
                · simp [hy, hc, not_le.mpr hy]
                · simp [hy, hc]
              · by_cases hc : (0 : ℝ) ≤ c <;> simp [hy, hc, not_lt.mp hy]
            rw [hpre]
            refine (hord c).union ?_
            split_ifs
            · exact measurableSet_Ioi.compl
            · exact MeasurableSet.empty
          exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-y)).aestronglyMeasurable.mul
            (hmPy.aestronglyMeasurable.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; simp [hy]))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
          have hPy_le1 : Py y ≤ 1 := by
            dsimp only [Py, volFrac]
            rw [div_le_one (by positivity)]
            have hvol_le : vol {x ∈ cube k | f 0 * Real.exp (-y) ≤ f x} ≤ vol (cube k) :=
              ENNReal.toReal_mono (Witnesses.cube_symmBody k).compact.measure_lt_top.ne
                (measure_mono (μ := volume) (hPy_sub y))
            rwa [Witnesses.vol_cube] at hvol_le
          have hPy_nn : 0 ≤ Py y := div_nonneg ENNReal.toReal_nonneg (by positivity)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hPy_nn)]
          nlinarith [Real.exp_pos (-y)]
      have hdom_int : IntegrableOn (fun y => Real.exp (-y) * ((1 + (16 : ℝ) ^ r * y ^ r) * Py (1 / 16)))
          (Ioi (0 : ℝ)) volume := by
        have hrew : (fun y : ℝ => Real.exp (-y) * ((1 + (16 : ℝ) ^ r * y ^ r) * Py (1 / 16))) =
            fun y => Py (1 / 16) * Real.exp (-y) + ((16 : ℝ) ^ r * Py (1 / 16)) * (y ^ r * Real.exp (-y)) := by
          ext y; ring
        rw [hrew]
        exact (hint_exp1.const_mul _).add (hint_mom.const_mul _)
      have hle_int : (1 - α) / f 0 ≤ C_r * Py (1 / 16) := by
        rw [hlayer_y]
        calc ∫ y in Ioi (0 : ℝ), Real.exp (-y) * Py y
            ≤ ∫ y in Ioi (0 : ℝ), Real.exp (-y) * ((1 + (16 : ℝ) ^ r * y ^ r) * Py (1 / 16)) :=
              setIntegral_mono_on hPy_int hdom_int measurableSet_Ioi fun y hy =>
                mul_le_mul_of_nonneg_left (hPy_bound y hy) (Real.exp_pos _).le
          _ = Py (1 / 16) * (∫ y in Ioi (0 : ℝ), Real.exp (-y)) +
              ((16 : ℝ) ^ r * Py (1 / 16)) * (∫ y in Ioi (0 : ℝ), y ^ r * Real.exp (-y)) := by
              have hrew : (fun y : ℝ => Real.exp (-y) * ((1 + (16 : ℝ) ^ r * y ^ r) * Py (1 / 16))) =
                  fun y => Py (1 / 16) * Real.exp (-y) + ((16 : ℝ) ^ r * Py (1 / 16)) * (y ^ r * Real.exp (-y)) := by
                ext y; ring
              rw [hrew, integral_add (hint_exp1.const_mul _) (hint_mom.const_mul _),
                integral_const_mul, integral_const_mul]
          _ ≤ C_r * Py (1 / 16) := by
              rw [hval_exp1, mul_one]
              have hPy16_nn : 0 ≤ Py (1 / 16) := div_nonneg ENNReal.toReal_nonneg (by positivity)
              dsimp only [C_r]
              nlinarith [show (0 : ℝ) ≤ (16 : ℝ) ^ r * Py (1 / 16) by positivity]
      rw [div_le_iff₀ (mul_pos hCr_pos hf0_pos)]
      have := (div_le_iff₀ hf0_pos).mp hle_int
      linarith
    -- Since f 0 * (1 - exp (-1/16)) ≤ f 0 / 16 < m / 4, Py (1 / 16) ≤ 1 - Ht t for all t > m / 4!
    have htail : ∀ t ∈ Ioo (m / 4) (f 0), (1 - α) / (C_r * f 0) ≤ 1 - Ht t := by
      intro t ht
      have hexp16 : 1 - 1 / 16 ≤ Real.exp (-(1 / 16 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
      have hsub16 : {x ∈ cube k | f 0 * Real.exp (-(1 / 16 : ℝ)) ≤ f x} ⊆ St t := by
        intro x hx
        refine ⟨hx.1, ?_⟩
        dsimp only [v]
        have h1 : f 0 - f 0 / 16 ≤ f 0 * Real.exp (-(1 / 16 : ℝ)) := by nlinarith
        linarith [hx.2, hcase1, ht.1]
      have hvol_le : Py (1 / 16) ≤ 1 - Ht t := by
        have h2 : volFrac (St t) = 1 - Ht t := by simp [Ht, missingFrac]
        rw [← h2]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hfin_St : volume (St t) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (μ := volume) (hSt_sub t)) (Witnesses.cube_symmBody k).compact.measure_lt_top).ne
        exact ENNReal.toReal_mono hfin_St (measure_mono (μ := volume) hsub16)
      exact le_trans hPy16_lb hvol_le
    have hS_lb := hlower_from_tail ((1 - α) / (C_r * f 0)) (by positivity) htail
    have hL1_le : (∫ x, |g x - α| ∂(cubeProb k)) ≤ 2 * (1 - α) := by
      have hrew : (fun x => |g x - α|) = fun x => |f x - (1 - α)| := by
        ext x; dsimp only [g]; rw [show 1 - f x - α = -(f x - (1 - α)) by ring, abs_neg]
      rw [hrew]
      have hfm_int : (∫ x, f x ∂(cubeProb k)) = 1 - α := by
        have hα : α = 1 - ∫ x, f x ∂(cubeProb k) := by
          change (∫ x, (1 - f x) ∂cubeProb k) = _; rw [integral_sub (integrable_const 1) hint_f]; simp
        linarith
      calc ∫ x, |f x - (1 - α)| ∂(cubeProb k)
          ≤ ∫ x, (f x + (1 - α)) ∂(cubeProb k) :=
            integral_mono_ae (hint_f.sub (integrable_const (1 - α))).abs (hint_f.add (integrable_const (1 - α)))
              ((ae_cubeProb_mem k).mono fun x hx => by
                rw [abs_le]; constructor <;> linarith [(hfbd x hx).1])
        _ = 2 * (1 - α) := by rw [integral_add hint_f (integrable_const (1 - α)), hfm_int]; simp; ring
    have hc_le : min c₁ c₂ ≤ c₂ := min_le_right _ _
    have hL1_nn : 0 ≤ ∫ x, |g x - α| ∂(cubeProb k) := integral_nonneg fun _ => abs_nonneg _
    have hprod : min c₁ c₂ * (1 - α) * (∫ x, |g x - α| ∂(cubeProb k)) ≤ c₂ * (1 - α) * (2 * (1 - α)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc_le h1α_pos.le) hL1_le hL1_nn (by positivity)
    have hsimp : c₂ * (1 - α) * (2 * (1 - α)) ≤ c_f * ((1 - α) / (C_r * f 0)) ^ 2 * (3 / 4 * m) := by
      have hstep1 : c_f * ((1 - α) / (C_r * f 0)) ^ 2 * (3 / 16 * f 0) ≤
          c_f * ((1 - α) / (C_r * f 0)) ^ 2 * (3 / 4 * m) := by
        have : 0 ≤ c_f * ((1 - α) / (C_r * f 0)) ^ 2 := by positivity
        nlinarith
      have hstep2 : c_f * ((1 - α) / (C_r * f 0)) ^ 2 * (3 / 16 * f 0) =
          (c_f * (3 / 16) / C_r ^ 2) * (1 - α) ^ 2 / f 0 := by
        field_simp [hCr_pos.ne', hf0_pos.ne']
      have hstep3 : c₂ * (1 - α) * (2 * (1 - α)) = (c_f * (3 / 16) / C_r ^ 2) * (1 - α) ^ 2 := by
        dsimp only [c₂]; ring
      have hdiv_ge : (c_f * (3 / 16) / C_r ^ 2) * (1 - α) ^ 2 ≤
          (c_f * (3 / 16) / C_r ^ 2) * (1 - α) ^ 2 / f 0 := by
        rw [le_div_iff₀ hf0_pos]
        have : 0 ≤ (c_f * (3 / 16) / C_r ^ 2) * (1 - α) ^ 2 := by positivity
        nlinarith
      linarith
    linarith

/-! ### Strong induction on `n` for Theorem 1.5 Part 1 -/

/-- Block-invariant strong induction: for any `n : ℕ`, partition `B` of `Fin n` with parts of
size `≤ r`, any bounded measurable block-invariant log-concave `f : Space n → [0, 1]`, and any
threshold `p₀ > 0`:
1. `0 ≤ ∫ totalScore * (1 - f) ∂(cubeProb n)`, and
2. `∫ |f - p₀| ∂(cubeProb n) ≤ (6 / (c₁ * p₀)) * ∫ totalScore * (1 - f) ∂(cubeProb n) + 3 * |∫ f - p₀|`. -/
private lemma block_induction (hL : Inputs.Goel278D_Local) (r : ℕ) (hr : 1 ≤ r) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (n : ℕ) (B : Finpartition (Finset.univ : Finset (Fin n))),
        (∀ b ∈ B.parts, b.card ≤ r) →
      ∀ (f : Space n → ℝ),
        Measurable f →
        (∀ x ∈ cube n, 0 ≤ f x ∧ f x ≤ 1) →
        (∀ b ∈ B.parts, ∀ x ∈ cube n, f (blockNeg b x) = f x) →
        (∀ x ∈ cube n, ∀ y ∈ cube n, ∀ t : ℝ, 0 < t → t < 1 →
          f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)) →
      ∀ (p₀ : ℝ), 0 < p₀ →
        0 ≤ (∫ x, totalScore x * (1 - f x) ∂(cubeProb n)) ∧
        (∫ x, |f x - p₀| ∂(cubeProb n)) ≤
          (6 / (c₁ * p₀)) * (∫ x, totalScore x * (1 - f x) ∂(cubeProb n)) +
          3 * |(∫ x, f x ∂(cubeProb n)) - p₀| := by
  obtain ⟨c₁, hc₁0, hone⟩ := one_block_conditional_bound hL r hr
  refine ⟨c₁, hc₁0, fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B hB_card f hfm hfbd hf_inv hflc p₀ hp₀
    haveI := cubeProb_isProbabilityMeasure n
    have hint_f : Integrable f (cubeProb n) :=
      Integrable.of_bound hfm.aestronglyMeasurable 1 (by
        filter_upwards [ae_cubeProb_mem n] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (hfbd x hx).1]; exact (hfbd x hx).2)
    -- Base case n = 0
    by_cases hn0 : n = 0
    · subst hn0
      have htot0 : ∀ x : Space 0, totalScore x = 0 := fun _ => by simp [totalScore]
      simp only [htot0, zero_mul, integral_zero, mul_zero, zero_add]
      refine ⟨le_rfl, ?_⟩
      -- On Space 0, f is constant!
      have hconst : ∀ x : Space 0, f x = f 0 := fun x => congrArg f (Subsingleton.elim x 0)
      have hint_eq : (∫ x, f x ∂(cubeProb 0)) = f 0 := by
        simp_rw [hconst]; simp
      have habs_eq : (∫ x, |f x - p₀| ∂(cubeProb 0)) = |f 0 - p₀| := by
        simp_rw [hconst]; simp
      rw [hint_eq, habs_eq]
      linarith [abs_nonneg (f 0 - p₀)]
    -- Inductive step n ≥ 1: pick a block b ∈ B.parts!
    have hparts_ne : B.parts.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsup := B.sup_parts
      rw [hemp, Finset.sup_empty] at hsup
      have h0 : (⟨0, Nat.pos_of_ne_zero hn0⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← hsup] at h0; simp at h0
    obtain ⟨b, hb_mem⟩ := hparts_ne
    have hb_ne : b.Nonempty := Finset.nonempty_iff_ne_empty.mpr (B.ne_bot hb_mem)
    set k := b.card with hk_def
    have hk1 : 1 ≤ k := Finset.card_pos.mpr hb_ne
    have hkr : k ≤ r := hB_card b hb_mem
    set m := n - k with hm_def
    have hm_lt : m < n := by omega
    have hkm : k + m = n := by
      have : k ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ b
      omega
    -- Build index equivalence Fin n ≃ Fin k ⊕ Fin m sending b to Fin k and bᶜ to Fin m!
    have hcard_b : Fintype.card {j : Fin n // j ∈ b} = k := by simp [hk_def]
    have hcard_bc : Fintype.card {j : Fin n // j ∉ b} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    let eb : {j : Fin n // j ∈ b} ≃ Fin k := Fintype.equivFinOfCardEq hcard_b
    let ebc : {j : Fin n // j ∉ b} ≃ Fin m := Fintype.equivFinOfCardEq hcard_bc
    let idx : Fin n ≃ (Fin k ⊕ Fin m) :=
      { toFun := fun j => if hj : j ∈ b then Sum.inl (eb ⟨j, hj⟩) else Sum.inr (ebc ⟨j, hj⟩)
        invFun := fun s => match s with
          | Sum.inl i => (eb.symm i).1
          | Sum.inr j => (ebc.symm j).1
        left_inv := fun j => by
          by_cases hj : j ∈ b
          · simp [hj]
          · simp [hj]
        right_inv := fun s => by
          rcases s with i | j
          · simp [(eb.symm i).2]
          · simp [(ebc.symm j).2] }
    let E : Space n ≃ᵐ Space k × Space m :=
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) idx).trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => ℝ))
    have hmpE : MeasurePreserving E volume volume :=
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => ℝ)).comp
        (volume_measurePreserving_piCongrLeft (fun _ => ℝ) idx)
    have hE_cube : E ⁻¹' (cube k ×ˢ cube m) = cube n := by
      ext x
      simp only [mem_preimage, mem_prod, Witnesses.cube_eq_pi, mem_univ_pi]
      constructor
      · rintro ⟨hkx, hmx⟩ j
        have h1 : E x = (fun i => x (idx.symm (Sum.inl i)), fun l => x (idx.symm (Sum.inr l))) := by
          refine Prod.ext (funext fun i => ?_) (funext fun l => ?_) <;>
            simp [E, MeasurableEquiv.trans_apply, MeasurableEquiv.sumPiEquivProdPi,
              MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
        by_cases hj : j ∈ b
        · have := hkx (eb ⟨j, hj⟩)
          rw [h1] at this
          have hsym : idx.symm (Sum.inl (eb ⟨j, hj⟩)) = j := by simp [idx]
          simpa [hsym] using this
        · have := hmx (ebc ⟨j, hj⟩)
          rw [h1] at this
          have hsym : idx.symm (Sum.inr (ebc ⟨j, hj⟩)) = j := by simp [idx]
          simpa [hsym] using this
      · intro hx
        have h1 : E x = (fun i => x (idx.symm (Sum.inl i)), fun l => x (idx.symm (Sum.inr l))) := by
          refine Prod.ext (funext fun i => ?_) (funext fun l => ?_) <;>
            simp [E, MeasurableEquiv.trans_apply, MeasurableEquiv.sumPiEquivProdPi,
              MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
        rw [h1]
        exact ⟨fun i => hx _, fun l => hx _⟩
    -- MeasurePreserving for cubeProb n → (cubeProb k).prod (cubeProb m)!
    have hmp_cp : MeasurePreserving E (cubeProb n) ((cubeProb k).prod (cubeProb m)) := by
      refine ⟨E.measurable, ?_⟩
      unfold cubeProb
      rw [Measure.map_smul, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← pow_add, hkm]
      congr 1
      · ext s hs
        rw [Measure.map_apply E.measurable hs, Measure.restrict_apply (hs.preimage E.measurable),
          Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.restrict_apply hs,
          ← hE_cube, ← preimage_inter,
          hmpE.measure_preimage (hs.inter ((Witnesses.cube_symmBody k).compact.isClosed.measurableSet.prod
            (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)).nullMeasurableSet]
      · exact E.measurable.aemeasurable
    -- Transported function f̃ (u, v) = f (E.symm (u, v)) and marginal F u = ∫ v, f̃ (u, v) ∂cubeProb m
    let f' : Space k × Space m → ℝ := fun q => f (E.symm q)
    let F : Space k → ℝ := fun u => ∫ v, f' (u, v) ∂(cubeProb m)
    have hE_symm_cube : ∀ u ∈ cube k, ∀ v ∈ cube m, E.symm (u, v) ∈ cube n := by
      intro u hu v hv
      have : E (E.symm (u, v)) ∈ cube k ×ˢ cube m := by rw [E.apply_symm_apply]; exact ⟨hu, hv⟩
      rwa [← hE_cube]
    have hE_symm_apply : ∀ (u : Space k) (v : Space m) (j : Fin n),
        E.symm (u, v) j = if hj : j ∈ b then u (eb ⟨j, hj⟩) else v (ebc ⟨j, hj⟩) := by
      intro u v j
      have h1 : E (E.symm (u, v)) = (u, v) := E.apply_symm_apply (u, v)
      have h2 : E (E.symm (u, v)) = (fun i => E.symm (u, v) (idx.symm (Sum.inl i)),
          fun l => E.symm (u, v) (idx.symm (Sum.inr l))) := by
        refine Prod.ext (funext fun i => ?_) (funext fun l => ?_) <;>
          simp [E, MeasurableEquiv.trans_apply, MeasurableEquiv.sumPiEquivProdPi,
            MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
      rw [h2] at h1
      by_cases hj : j ∈ b
      · rw [dif_pos hj]
        have hu := congrFun (congrArg Prod.fst h1) (eb ⟨j, hj⟩)
        have hsym : idx.symm (Sum.inl (eb ⟨j, hj⟩)) = j := by simp [idx]
        simpa [hsym] using hu
      · rw [dif_neg hj]
        have hv := congrFun (congrArg Prod.snd h1) (ebc ⟨j, hj⟩)
        have hsym : idx.symm (Sum.inr (ebc ⟨j, hj⟩)) = j := by simp [idx]
        simpa [hsym] using hv
    -- Induced Finpartition B' on Fin m from B.parts.erase b!
    let mapPart : Finset (Fin n) → Finset (Fin m) := fun s =>
      Finset.univ.filter fun l : Fin m => (ebc.symm l).1 ∈ s
    let parts' : Finset (Finset (Fin m)) := (B.parts.erase b).image mapPart
    let B' : Finpartition (Finset.univ : Finset (Fin m)) :=
      { parts := parts'
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro p₁ hp₁ p₂ hp₂ hne
          simp only [parts', Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
          obtain ⟨s₁, hs₁, rfl⟩ := hp₁
          obtain ⟨s₂, hs₂, rfl⟩ := hp₂
          have hs12 : s₁ ≠ s₂ := fun h => hne (by rw [h])
          have hdisj := B.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hs₁) (Finset.mem_of_mem_erase hs₂) hs12
          change Disjoint (mapPart s₁) (mapPart s₂)
          rw [Finset.disjoint_left]
          intro l hl₁ hl₂
          simp only [mapPart, Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
          exact Finset.disjoint_left.mp hdisj hl₁ hl₂
        sup_parts := by
          ext l
          simp only [Finset.mem_univ, iff_true, Finset.mem_sup, parts', Finset.mem_image, mapPart,
            Finset.mem_filter, true_and]
          have hmem_u : (ebc.symm l).1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          rw [← B.sup_parts, Finset.mem_sup] at hmem_u
          obtain ⟨s, hsB, hls⟩ := hmem_u
          have hls' : (ebc.symm l).1 ∈ s := hls
          have hsb : s ≠ b := fun h => (ebc.symm l).2 (h ▸ hls')
          exact ⟨mapPart s, ⟨s, Finset.mem_erase.mpr ⟨hsb, hsB⟩, rfl⟩, by simpa [mapPart] using hls'⟩
        bot_notMem := by
          intro hbot
          rw [Finset.mem_image] at hbot
          obtain ⟨s, hs, hemp⟩ := hbot
          obtain ⟨hs_neb, hs_B⟩ := Finset.mem_erase.mp hs
          obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp (B.ne_bot hs_B)
          have hjb : j ∉ b := Finset.disjoint_left.mp
            (B.supIndep.pairwiseDisjoint hs_B hb_mem hs_neb) hj
          have hmem : ebc ⟨j, hjb⟩ ∈ mapPart s := by
            simp only [mapPart, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
            exact hj
          rw [hemp] at hmem; simp at hmem }
    have hB'_card : ∀ s' ∈ B'.parts, s'.card ≤ r := by
      intro s' hs'
      rw [show B'.parts = (B.parts.erase b).image mapPart from rfl, Finset.mem_image] at hs'
      obtain ⟨s, hs, rfl⟩ := hs'
      have hcard_le : (mapPart s).card ≤ s.card := by
        refine Finset.card_le_card_of_injOn (fun l => (ebc.symm l).1) ?_ ?_
        · intro l hl; simp only [mapPart, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢; exact hl
        · intro l₁ _ l₂ _ heq; exact ebc.symm.injective (Subtype.ext heq)
      exact le_trans hcard_le (hB_card s (Finset.mem_of_mem_erase hs))
    -- Total score splits: totalScore (E.symm (u, v)) = totalScore u + totalScore v!
    have htot_split : ∀ (u : Space k) (v : Space m),
        totalScore (E.symm (u, v)) = totalScore u + totalScore v := by
      intro u v
      unfold totalScore
      rw [← Finset.sum_add_sum_compl b]
      congr 1
      · refine Finset.sum_bij (fun j hj => eb ⟨j, hj⟩) (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => congrArg Subtype.val (eb.injective h))
          (fun i _ => ⟨(eb.symm i).1, (eb.symm i).2, by simp⟩)
          (fun j hj => by simp [coordScore, hE_symm_apply u v j, hj])
      · refine Finset.sum_bij (fun j hj => ebc ⟨j, by simpa using hj⟩) (fun _ _ => Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h => congrArg Subtype.val (ebc.injective h))
          (fun l _ => ⟨(ebc.symm l).1, by simpa using (ebc.symm l).2, by simp⟩)
          (fun j hj => by
            have hjb : j ∉ b := by simpa using hj
            simp [coordScore, hE_symm_apply u v j, hjb])
    -- Slice properties for each fixed u ∈ cube k: v ↦ f' (u, v) satisfies IH!
    have hslice_IH : ∀ u ∈ cube k,
        0 ≤ (∫ v, totalScore v * (1 - f' (u, v)) ∂(cubeProb m)) ∧
        (∫ v, |f' (u, v) - p₀| ∂(cubeProb m)) ≤
          (6 / (c₁ * p₀)) * (∫ v, totalScore v * (1 - f' (u, v)) ∂(cubeProb m)) +
          3 * |F u - p₀| := by
      intro u hu
      refine ih m hm_lt B' hB'_card (fun v => f' (u, v))
        (hfm.comp (E.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        (fun v hv => hfbd _ (hE_symm_cube u hu v hv))
        (fun s' hs' v hv => ?_)
        (fun v₁ hv₁ v₂ hv₂ t ht0 ht1 => ?_) p₀ hp₀
      · rw [show B'.parts = (B.parts.erase b).image mapPart from rfl, Finset.mem_image] at hs'
        obtain ⟨s, hs, rfl⟩ := hs'
        have hsB : s ∈ B.parts := Finset.mem_of_mem_erase hs
        have hsb : s ≠ b := (Finset.mem_erase.mp hs).1
        have hdisj := B.supIndep.pairwiseDisjoint hsB hb_mem hsb
        have hbn : E.symm (u, blockNeg (mapPart s) v) = blockNeg s (E.symm (u, v)) := by
          ext j
          rw [hE_symm_apply, blockNeg, hE_symm_apply]
          by_cases hjb : j ∈ b
          · have hjs : j ∉ s := fun h => Finset.disjoint_left.mp hdisj h hjb
            simp [hjb, hjs]
          · simp only [dif_neg hjb, blockNeg, mapPart, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.symm_apply_apply]
        change f (E.symm (u, blockNeg (mapPart s) v)) = f (E.symm (u, v))
        rw [hbn]
        exact hf_inv s hsB _ (hE_symm_cube u hu v hv)
      · have hlin : E.symm (u, (1 - t) • v₁ + t • v₂) =
            (1 - t) • E.symm (u, v₁) + t • E.symm (u, v₂) := by
          ext j
          rw [hE_symm_apply]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hE_symm_apply]
          by_cases hjb : j ∈ b
          · simp only [dif_pos hjb]; ring
          · simp only [dif_neg hjb]
        change f (E.symm (u, v₁)) ^ (1 - t) * f (E.symm (u, v₂)) ^ t ≤ f (E.symm (u, (1 - t) • v₁ + t • v₂))
        rw [hlin]
        exact hflc _ (hE_symm_cube u hu v₁ hv₁) _ (hE_symm_cube u hu v₂ hv₂) t ht0 ht1
    -- Marginal F properties on cube k: measurable, 0 ≤ F ≤ 1, even, log-concave (by Prékopa–Leindler!)
    haveI := cubeProb_isProbabilityMeasure k
    haveI := cubeProb_isProbabilityMeasure m
    have hFm : Measurable F := by
      have hf'_m : Measurable (Function.uncurry fun (u : Space k) (v : Space m) => f' (u, v)) :=
        hfm.comp E.symm.measurable
      exact hf'_m.stronglyMeasurable.integral_prod_right'.measurable
    have hFbd : ∀ u ∈ cube k, 0 ≤ F u ∧ F u ≤ 1 := by
      intro u hu
      have hfu_int : Integrable (fun v => f' (u, v)) (cubeProb m) :=
        Integrable.of_bound (hfm.comp (E.symm.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
          ((ae_cubeProb_mem m).mono fun v hv => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hfbd _ (hE_symm_cube u hu v hv)).1]
            exact (hfbd _ (hE_symm_cube u hu v hv)).2)
      refine ⟨integral_nonneg_of_ae ((ae_cubeProb_mem m).mono fun v hv => (hfbd _ (hE_symm_cube u hu v hv)).1), ?_⟩
      calc F u ≤ ∫ _v, (1 : ℝ) ∂(cubeProb m) :=
            integral_mono_ae hfu_int (integrable_const 1)
              ((ae_cubeProb_mem m).mono fun v hv => (hfbd _ (hE_symm_cube u hu v hv)).2)
        _ = 1 := by simp
    have hFev : ∀ u ∈ cube k, F (-u) = F u := by
      intro u hu
      refine integral_congr_ae ((ae_cubeProb_mem m).mono fun v hv => ?_)
      have hbn : E.symm (-u, v) = blockNeg b (E.symm (u, v)) := by
        ext j; rw [hE_symm_apply, blockNeg, hE_symm_apply]
        by_cases hjb : j ∈ b <;> simp [hjb]
      change f (E.symm (-u, v)) = f (E.symm (u, v))
      rw [hbn]
      exact hf_inv b hb_mem _ (hE_symm_cube u hu v hv)
    have hFlc : ∀ u₁ ∈ cube k, ∀ u₂ ∈ cube k, ∀ t : ℝ, 0 < t → t < 1 →
        F u₁ ^ (1 - t) * F u₂ ^ t ≤ F ((1 - t) • u₁ + t • u₂) := by
      intro u₁ hu₁ u₂ hu₂ t ht0 ht1
      have h1t : 0 < 1 - t := by linarith
      set u := (1 - t) • u₁ + t • u₂ with hu_def
      have huQ : u ∈ cube k := (Witnesses.cube_symmBody k).convex hu₁ hu₂ h1t.le ht0.le (by ring)
      let φ₁ : Space m → ℝ≥0∞ := (cube m).indicator fun v => ENNReal.ofReal (f' (u₁, v))
      let φ₂ : Space m → ℝ≥0∞ := (cube m).indicator fun v => ENNReal.ofReal (f' (u₂, v))
      let φ₃ : Space m → ℝ≥0∞ := (cube m).indicator fun v => ENNReal.ofReal (f' (u, v))
      have hPL := PDE.PrekopaLeindlerProof.ennreal_vec m h1t (by linarith : 1 - t < 1)
        (f := φ₁) (g := φ₂) (k := φ₃)
        ((ENNReal.measurable_ofReal.comp (hfm.comp (E.symm.measurable.comp (measurable_const.prodMk measurable_id)))).indicator
          (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
        ((ENNReal.measurable_ofReal.comp (hfm.comp (E.symm.measurable.comp (measurable_const.prodMk measurable_id)))).indicator
          (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
        ((ENNReal.measurable_ofReal.comp (hfm.comp (E.symm.measurable.comp (measurable_const.prodMk measurable_id)))).indicator
          (Witnesses.cube_symmBody m).compact.isClosed.measurableSet)
        (fun v₁ v₂ => by
          rw [show 1 - (1 - t) = t by ring]
          by_cases hv₁ : v₁ ∈ cube m
          · by_cases hv₂ : v₂ ∈ cube m
            · have hv12 : (1 - t) • v₁ + t • v₂ ∈ cube m :=
                (Witnesses.cube_symmBody m).convex hv₁ hv₂ h1t.le ht0.le (by ring)
              simp only [φ₁, φ₂, φ₃, indicator_of_mem hv₁, indicator_of_mem hv₂, indicator_of_mem hv12]
              rw [ENNReal.ofReal_rpow_of_nonneg (hfbd _ (hE_symm_cube u₁ hu₁ v₁ hv₁)).1 h1t.le,
                ENNReal.ofReal_rpow_of_nonneg (hfbd _ (hE_symm_cube u₂ hu₂ v₂ hv₂)).1 ht0.le,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (hfbd _ (hE_symm_cube u₁ hu₁ v₁ hv₁)).1 _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hlin : E.symm (u, (1 - t) • v₁ + t • v₂) =
                  (1 - t) • E.symm (u₁, v₁) + t • E.symm (u₂, v₂) := by
                ext j; rw [hE_symm_apply]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hE_symm_apply]
                by_cases hjb : j ∈ b <;> simp [hjb, hu_def]
              change f (E.symm (u₁, v₁)) ^ (1 - t) * f (E.symm (u₂, v₂)) ^ t ≤ f (E.symm (u, (1 - t) • v₁ + t • v₂))
              rw [hlin]
              exact hflc _ (hE_symm_cube u₁ hu₁ v₁ hv₁) _ (hE_symm_cube u₂ hu₂ v₂ hv₂) t ht0 ht1
            · simp [φ₂, indicator_of_notMem hv₂, ENNReal.zero_rpow_of_pos ht0]
          · simp [φ₁, indicator_of_notMem hv₁, ENNReal.zero_rpow_of_pos h1t])
      rw [show 1 - (1 - t) = t by ring] at hPL
      have hlint_eq : ∀ w ∈ cube k, (∫⁻ v : Space m, (cube m).indicator (fun v => ENNReal.ofReal (f' (w, v))) v) =
          ENNReal.ofReal ((2 : ℝ) ^ m * F w) := by
        intro w hw
        haveI : IsFiniteMeasure (volume.restrict (cube m)) :=
          ⟨by simpa using (Witnesses.cube_symmBody m).compact.measure_lt_top⟩
        have hint_w : IntegrableOn (fun v : Space m => f' (w, v)) (cube m) volume :=
          Integrable.of_bound (hfm.comp (E.symm.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
            ((ae_restrict_mem (Witnesses.cube_symmBody m).compact.isClosed.measurableSet).mono fun v hv => by
              rw [Real.norm_eq_abs, abs_of_nonneg (hfbd _ (hE_symm_cube w hw v hv)).1]
              exact (hfbd _ (hE_symm_cube w hw v hv)).2)
        rw [lintegral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet,
          ← ofReal_integral_eq_lintegral_ofReal hint_w
            (ae_restrict_of_forall_mem (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
              fun v hv => (hfbd _ (hE_symm_cube w hw v hv)).1)]
        congr 1
        dsimp only [F]; unfold cubeProb
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      rw [show φ₁ = (cube m).indicator fun v => ENNReal.ofReal (f' (u₁, v)) from rfl,
        show φ₂ = (cube m).indicator fun v => ENNReal.ofReal (f' (u₂, v)) from rfl,
        show φ₃ = (cube m).indicator fun v => ENNReal.ofReal (f' (u, v)) from rfl,
        hlint_eq u₁ hu₁, hlint_eq u₂ hu₂, hlint_eq u huQ] at hPL
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h2pos.le (hFbd u₁ hu₁).1) h1t.le,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg h2pos.le (hFbd u₂ hu₂).1) ht0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg h2pos.le (hFbd u₁ hu₁).1) _),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg h2pos.le (hFbd u huQ).1)] at hPL
      rw [Real.mul_rpow h2pos.le (hFbd u₁ hu₁).1, Real.mul_rpow h2pos.le (hFbd u₂ hu₂).1] at hPL
      have hrew : ((2 : ℝ) ^ m) ^ (1 - t) * F u₁ ^ (1 - t) * (((2 : ℝ) ^ m) ^ t * F u₂ ^ t) =
          (2 : ℝ) ^ m * (F u₁ ^ (1 - t) * F u₂ ^ t) := by
        calc ((2 : ℝ) ^ m) ^ (1 - t) * F u₁ ^ (1 - t) * (((2 : ℝ) ^ m) ^ t * F u₂ ^ t)
            = (((2 : ℝ) ^ m) ^ (1 - t) * ((2 : ℝ) ^ m) ^ t) * (F u₁ ^ (1 - t) * F u₂ ^ t) := by ring
          _ = (2 : ℝ) ^ m * (F u₁ ^ (1 - t) * F u₂ ^ t) := by
              rw [← Real.rpow_add h2pos, sub_add_cancel, Real.rpow_one]
      rw [hrew] at hPL
      exact le_of_mul_le_mul_left hPL h2pos
    -- Fubini decompositions of ∫ f, ∫ |f - p₀|, and ∫ totalScore * (1 - f)!
    have hfub_cp : ∀ (H : Space k × Space m → ℝ), Measurable H → (∃ M_H, ∀ q ∈ cube k ×ˢ cube m, |H q| ≤ M_H) →
        Integrable (fun u => ∫ v, H (u, v) ∂(cubeProb m)) (cubeProb k) ∧
        (∫ x, H (E x) ∂(cubeProb n)) = ∫ u, ∫ v, H (u, v) ∂(cubeProb m) ∂(cubeProb k) := by
      intro H hHm ⟨MH, hMH⟩
      have hHint : Integrable H ((cubeProb k).prod (cubeProb m)) := by
        refine Integrable.of_bound hHm.aestronglyMeasurable (max MH 0) ?_
        have hae : ∀ᵐ q ∂((cubeProb k).prod (cubeProb m)), q ∈ cube k ×ˢ cube m := by
          have hprod_ae : ∀ᵐ q ∂((cubeProb k).prod (cubeProb m)), q.1 ∈ cube k ∧ q.2 ∈ cube m := by
            have h1 : (cubeProb k) (cube k)ᶜ = 0 := by
              have := ae_cubeProb_mem k; rwa [ae_iff] at this
            have h2 : (cubeProb m) (cube m)ᶜ = 0 := by
              have := ae_cubeProb_mem m; rwa [ae_iff] at this
            rw [ae_iff]
            have hsub : {q : Space k × Space m | ¬ (q.1 ∈ cube k ∧ q.2 ∈ cube m)} ⊆
                ((cube k)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (cube m)ᶜ) := by
              rintro ⟨u, v⟩ hq; by_cases hu : u ∈ cube k
              · right; exact ⟨mem_univ _, fun hv => hq ⟨hu, hv⟩⟩
              · left; exact ⟨hu, mem_univ _⟩
            refine measure_mono_null hsub (measure_union_null ?_ ?_)
            · rw [Measure.prod_prod, h1, zero_mul]
            · rw [Measure.prod_prod, h2, mul_zero]
          exact hprod_ae
        filter_upwards [hae] with q hq
        rw [Real.norm_eq_abs]; exact le_trans (hMH q hq) (le_max_left _ _)
      refine ⟨hHint.integral_prod_left, ?_⟩
      rw [← integral_prod H hHint, ← hmp_cp.integral_comp E.measurableEmbedding H]
    -- Apply hfub_cp to f', |f' - p₀|, totalScore_k * (1 - f'), totalScore_m * (1 - f')!
    have hmean_F : (∫ u, F u ∂(cubeProb k)) = ∫ x, f x ∂(cubeProb n) := by
      have h1 := (hfub_cp f' (hfm.comp E.symm.measurable) ⟨1, fun q hq => by
        rw [abs_of_nonneg (hfbd _ (hE_symm_cube q.1 hq.1 q.2 hq.2)).1]
        exact (hfbd _ (hE_symm_cube q.1 hq.1 q.2 hq.2)).2⟩).2
      have hrew : (fun x => f' (E x)) = f := by ext x; simp [f']
      rw [hrew] at h1; exact h1.symm
    have hL1_fub := hfub_cp (fun q => |f' q - p₀|)
      (continuous_abs.measurable.comp ((hfm.comp E.symm.measurable).sub measurable_const))
      ⟨1 + p₀, fun q hq => by
        have h1 := hfbd _ (hE_symm_cube q.1 hq.1 q.2 hq.2)
        rw [abs_abs, abs_le]; constructor <;> linarith⟩
    have htot_k_bd : ∀ u ∈ cube k, |totalScore u| ≤ 2 * (k : ℝ) := fun u hu => by
      unfold totalScore
      calc |∑ i : Fin k, coordScore i u| ≤ ∑ i : Fin k, |coordScore i u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin k, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
            have hx1 : |u i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi k ▸ hu) i (mem_univ i))
            have hx2 : (u i) ^ 2 ≤ 1 := by nlinarith [sq_abs (u i), abs_nonneg (u i)]
            unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u i)]
        _ = 2 * (k : ℝ) := by simp [mul_comm]
    have htot_m_bd : ∀ v ∈ cube m, |totalScore v| ≤ 2 * (m : ℝ) := fun v hv => by
      unfold totalScore
      calc |∑ i : Fin m, coordScore i v| ≤ ∑ i : Fin m, |coordScore i v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
            have hx1 : |v i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi m ▸ hv) i (mem_univ i))
            have hx2 : (v i) ^ 2 ≤ 1 := by nlinarith [sq_abs (v i), abs_nonneg (v i)]
            unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v i)]
        _ = 2 * (m : ℝ) := by simp [mul_comm]
    have hDx_fub := hfub_cp (fun q => totalScore q.1 * (1 - f' q))
      (((by unfold totalScore coordScore; fun_prop : Continuous (totalScore (n := k))).measurable.comp measurable_fst).mul
        (measurable_const.sub (hfm.comp E.symm.measurable)))
      ⟨2 * (k : ℝ), fun q hq => by
        have h1 := hfbd _ (hE_symm_cube q.1 hq.1 q.2 hq.2)
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - f' q)]
        nlinarith [htot_k_bd q.1 hq.1, abs_nonneg (totalScore q.1)]⟩
    have hDy_fub := hfub_cp (fun q => totalScore q.2 * (1 - f' q))
      (((by unfold totalScore coordScore; fun_prop : Continuous (totalScore (n := m))).measurable.comp measurable_snd).mul
        (measurable_const.sub (hfm.comp E.symm.measurable)))
      ⟨2 * (m : ℝ), fun q hq => by
        have h1 := hfbd _ (hE_symm_cube q.1 hq.1 q.2 hq.2)
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - f' q)]
        nlinarith [htot_m_bd q.2 hq.2, abs_nonneg (totalScore q.2)]⟩
    -- Express ∫ totalScore * (1 - f) = (∫ totalScore u * (1 - F u)) + (∫ u, ∫ v, totalScore v * (1 - f' (u, v)))!
    have hSx_eq : (∫ u, ∫ v, totalScore u * (1 - f' (u, v)) ∂(cubeProb m) ∂(cubeProb k)) =
        ∫ u, totalScore u * (1 - F u) ∂(cubeProb k) := by
      refine integral_congr_ae ((ae_cubeProb_mem k).mono fun u hu => ?_)
      dsimp only
      rw [integral_const_mul]
      congr 1
      have hfu_int : Integrable (fun v => f' (u, v)) (cubeProb m) :=
        Integrable.of_bound (hfm.comp (E.symm.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
          ((ae_cubeProb_mem m).mono fun v hv => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hfbd _ (hE_symm_cube u hu v hv)).1]
            exact (hfbd _ (hE_symm_cube u hu v hv)).2)
      rw [integral_sub (integrable_const 1) hfu_int]; simp [F]
    have hS_split : (∫ x, totalScore x * (1 - f x) ∂(cubeProb n)) =
        (∫ u, totalScore u * (1 - F u) ∂(cubeProb k)) +
        ∫ u, (∫ v, totalScore v * (1 - f' (u, v)) ∂(cubeProb m)) ∂(cubeProb k) := by
      have hfun : (fun x : Space n => totalScore x * (1 - f x)) =
          fun x => totalScore (E x).1 * (1 - f' (E x)) + totalScore (E x).2 * (1 - f' (E x)) := by
        ext x
        have heq := htot_split (E x).1 (E x).2
        simp only [Prod.mk.eta, E.symm_apply_apply] at heq
        simp only [f', E.symm_apply_apply, heq]; ring
      have hint1 : Integrable (fun x => totalScore (E x).1 * (1 - f' (E x))) (cubeProb n) :=
        Integrable.of_bound
          ((((by unfold totalScore coordScore; fun_prop : Continuous (totalScore (n := k))).measurable.comp
            (measurable_fst.comp E.measurable)).mul (measurable_const.sub (hfm.comp (E.symm.measurable.comp E.measurable)))).aestronglyMeasurable)
          (2 * (k : ℝ)) ((ae_cubeProb_mem n).mono fun x hx => by
            have hEx : E x ∈ cube k ×ˢ cube m := by rwa [← hE_cube] at hx
            have h1 := hfbd x hx
            simp only [f', E.symm_apply_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - f x)]
            nlinarith [htot_k_bd (E x).1 hEx.1, abs_nonneg (totalScore (E x).1)])
      have hint2 : Integrable (fun x => totalScore (E x).2 * (1 - f' (E x))) (cubeProb n) :=
        Integrable.of_bound
          ((((by unfold totalScore coordScore; fun_prop : Continuous (totalScore (n := m))).measurable.comp
            (measurable_snd.comp E.measurable)).mul (measurable_const.sub (hfm.comp (E.symm.measurable.comp E.measurable)))).aestronglyMeasurable)
          (2 * (m : ℝ)) ((ae_cubeProb_mem n).mono fun x hx => by
            have hEx : E x ∈ cube k ×ˢ cube m := by rwa [← hE_cube] at hx
            have h1 := hfbd x hx
            simp only [f', E.symm_apply_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - f x)]
            nlinarith [htot_m_bd (E x).2 hEx.2, abs_nonneg (totalScore (E x).2)])
      rw [hfun, integral_add hint1 hint2, hDx_fub.2, hDy_fub.2, hSx_eq]
    -- Apply one_block_conditional_bound to F on Space k!
    set p := ∫ x, f x ∂(cubeProb n) with hp_def
    have hp_nn : 0 ≤ p := integral_nonneg_of_ae ((ae_cubeProb_mem n).mono fun x hx => (hfbd x hx).1)
    have hF_one := hone k hk1 hkr F hFm hFbd hFev hFlc
    have hαF : (∫ u, (1 - F u) ∂(cubeProb k)) = 1 - p := by
      have hint_F : Integrable F (cubeProb k) :=
        Integrable.of_bound hFm.aestronglyMeasurable 1 ((ae_cubeProb_mem k).mono fun u hu => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hFbd u hu).1]; exact (hFbd u hu).2)
      rw [integral_sub (integrable_const 1) hint_F, hmean_F]; simp [p]
    have hF_bound : c₁ * p * (∫ u, |F u - p| ∂(cubeProb k)) ≤ ∫ u, totalScore u * (1 - F u) ∂(cubeProb k) := by
      dsimp only at hF_one
      rw [hαF, show 1 - (1 - p) = p by ring] at hF_one
      have hrew : (fun u => |(1 - F u) - (1 - p)|) = fun u => |F u - p| := by
        ext u; rw [show (1 - F u) - (1 - p) = -(F u - p) by ring, abs_neg]
      rwa [hrew] at hF_one
    have hSx_nn : 0 ≤ ∫ u, totalScore u * (1 - F u) ∂(cubeProb k) :=
      le_trans (mul_nonneg (mul_nonneg hc₁0.le hp_nn) (integral_nonneg fun _ => abs_nonneg _)) hF_bound
    have hSy_nn : 0 ≤ ∫ u, (∫ v, totalScore v * (1 - f' (u, v)) ∂(cubeProb m)) ∂(cubeProb k) :=
      integral_nonneg_of_ae ((ae_cubeProb_mem k).mono fun u hu => (hslice_IH u hu).1)
    have hS_nn : 0 ≤ ∫ x, totalScore x * (1 - f x) ∂(cubeProb n) := by rw [hS_split]; linarith
    refine ⟨hS_nn, ?_⟩
    -- Now the 6-line fixed-threshold split: p < p₀ / 2 vs p ≥ p₀ / 2!
    by_cases hp_small : p < p₀ / 2
    · have hL1_le : (∫ x, |f x - p₀| ∂(cubeProb n)) ≤ p + p₀ := by
        calc ∫ x, |f x - p₀| ∂(cubeProb n)
            ≤ ∫ x, (f x + p₀) ∂(cubeProb n) :=
              integral_mono_ae (hint_f.sub (integrable_const p₀)).abs (hint_f.add (integrable_const p₀))
                ((ae_cubeProb_mem n).mono fun x hx => by rw [abs_le]; constructor <;> linarith [(hfbd x hx).1])
          _ = p + p₀ := by rw [integral_add hint_f (integrable_const p₀)]; simp [p]
      have h3abs : p + p₀ ≤ 3 * |p - p₀| := by
        rw [abs_of_neg (by linarith)]; linarith
      have hS_term_nn : 0 ≤ (6 / (c₁ * p₀)) * (∫ x, totalScore x * (1 - f x) ∂(cubeProb n)) :=
        mul_nonneg (by positivity) hS_nn
      linarith
    · push_neg at hp_small
      -- Average hslice_IH over u ∈ cube k!
      have hint_F : Integrable F (cubeProb k) :=
        Integrable.of_bound hFm.aestronglyMeasurable 1 ((ae_cubeProb_mem k).mono fun u hu => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hFbd u hu).1]; exact (hFbd u hu).2)
      have havg_IH : (∫ x, |f x - p₀| ∂(cubeProb n)) ≤
          (6 / (c₁ * p₀)) * (∫ u, (∫ v, totalScore v * (1 - f' (u, v)) ∂(cubeProb m)) ∂(cubeProb k)) +
          3 * ∫ u, |F u - p₀| ∂(cubeProb k) := by
        have h1 := hL1_fub.2
        have hrew : (fun x => |f' (E x) - p₀|) = fun x => |f x - p₀| := by ext x; simp [f']
        rw [hrew] at h1
        rw [h1]
        have hint_a : Integrable (fun u => (6 / (c₁ * p₀)) * ∫ v, totalScore v * (1 - f' (u, v)) ∂(cubeProb m)) (cubeProb k) :=
          hDy_fub.1.const_mul (6 / (c₁ * p₀))
        have hint_b : Integrable (fun u => 3 * |F u - p₀|) (cubeProb k) :=
          (hint_F.sub (integrable_const p₀)).abs.const_mul 3
        have hint_ab : Integrable (fun u => (6 / (c₁ * p₀)) * (∫ v, totalScore v * (1 - f' (u, v)) ∂(cubeProb m)) +
            3 * |F u - p₀|) (cubeProb k) := hint_a.add hint_b
        have hmono := integral_mono_ae hL1_fub.1 hint_ab
          ((ae_cubeProb_mem k).mono fun u hu => (hslice_IH u hu).2)
        rw [integral_add hint_a hint_b, integral_const_mul, integral_const_mul] at hmono
        exact hmono
      have htri : (∫ u, |F u - p₀| ∂(cubeProb k)) ≤ (∫ u, |F u - p| ∂(cubeProb k)) + |p - p₀| := by
        have hint_a : Integrable (fun u => |F u - p|) (cubeProb k) := (hint_F.sub (integrable_const p)).abs
        calc ∫ u, |F u - p₀| ∂(cubeProb k)
            ≤ ∫ u, (|F u - p| + |p - p₀|) ∂(cubeProb k) :=
              integral_mono_ae (hint_F.sub (integrable_const p₀)).abs
                (hint_a.add (integrable_const |p - p₀|))
                (Eventually.of_forall fun u => by
                  have := abs_add_le (F u - p) (p - p₀); simpa [sub_add_sub_cancel] using this)
          _ = (∫ u, |F u - p| ∂(cubeProb k)) + |p - p₀| := by
              rw [integral_add hint_a (integrable_const _)]; simp
      have h3F : 3 * (∫ u, |F u - p| ∂(cubeProb k)) ≤
          (6 / (c₁ * p₀)) * (∫ u, totalScore u * (1 - F u) ∂(cubeProb k)) := by
        have h1 : (c₁ * p₀ / 2) * (∫ u, |F u - p| ∂(cubeProb k)) ≤
            c₁ * p * (∫ u, |F u - p| ∂(cubeProb k)) :=
          mul_le_mul_of_nonneg_right (by nlinarith : c₁ * p₀ / 2 ≤ c₁ * p) (integral_nonneg fun _ => abs_nonneg _)
        have h2 : (c₁ * p₀ / 2) * (∫ u, |F u - p| ∂(cubeProb k)) ≤
            ∫ u, totalScore u * (1 - F u) ∂(cubeProb k) := le_trans h1 hF_bound
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 6 / (c₁ * p₀))
        have hsimp : (6 / (c₁ * p₀)) * ((c₁ * p₀ / 2) * (∫ u, |F u - p| ∂(cubeProb k))) =
            3 * (∫ u, |F u - p| ∂(cubeProb k)) := by
          field_simp [hc₁0.ne', hp₀.ne']; ring
        linarith
      rw [hS_split]
      nlinarith [havg_IH, htri, h3F]

/-- **Theorem 1.5 Part 1 (`th:trace`, §14).** -/
theorem theorem_1_5_lower (hL : Inputs.Goel278D_Local) :
    ∀ (r : ℕ), 1 ≤ r → ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (B : Finpartition (Finset.univ : Finset (Fin n))),
        (∀ b ∈ B.parts, b.card ≤ r) →
      ∀ (K : Set (Space n)), ConvexBody K → K ⊆ cube n → BlockInvariant B K →
        c * (volFrac K) ^ 2 * (1 - volFrac K) ≤ missingTrace K := by
  intro r hr
  obtain ⟨c₁, hc₁0, hind⟩ := block_induction hL r hr
  refine ⟨c₁ / 3, by positivity, fun n hn B hB_card K hK hK_sub hB_inv => ?_⟩
  haveI := cubeProb_isProbabilityMeasure n
  let f : Space n → ℝ := K.indicator (fun _ => (1 : ℝ))
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hfm : Measurable f := measurable_const.indicator hKm
  have hfbd : ∀ x ∈ cube n, 0 ≤ f x ∧ f x ≤ 1 := fun x _ => by
    by_cases hx : x ∈ K <;> simp [f, hx]
  have hf_inv : ∀ b ∈ B.parts, ∀ x ∈ cube n, f (blockNeg b x) = f x := by
    intro b hb x _
    have hinv : blockNeg b (blockNeg b x) = x := by
      ext i; by_cases hi : i ∈ b <;> simp [blockNeg, hi]
    have hiff : blockNeg b x ∈ K ↔ x ∈ K :=
      ⟨fun h => by have := hB_inv b hb _ h; rwa [hinv] at this, hB_inv b hb x⟩
    dsimp only [f]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem (hiff.mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt hiff.mp hx), indicator_of_notMem hx]
  have hflc : ∀ x ∈ cube n, ∀ y ∈ cube n, ∀ t : ℝ, 0 < t → t < 1 →
      f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y) := by
    intro x _ y _ t ht0 ht1
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K
      · have hxy : (1 - t) • x + t • y ∈ K := hK.convex hx hy (by linarith) ht0.le (by ring)
        simp [f, hx, hy, hxy]
      · simp only [f, indicator_of_notMem hy, Real.zero_rpow ht0.ne', mul_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
    · simp only [f, indicator_of_notMem hx, Real.zero_rpow (by linarith : 1 - t ≠ 0), zero_mul]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hp_pos : 0 < volFrac K := div_pos hK.vol_pos (by positivity)
  have hp_le1 : volFrac K ≤ 1 := by
    rw [volFrac, div_le_one (by positivity)]
    have hvol_le : vol K ≤ vol (cube n) :=
      ENNReal.toReal_mono (Witnesses.cube_symmBody n).compact.measure_lt_top.ne
        (measure_mono (μ := volume) hK_sub)
    rwa [Witnesses.vol_cube] at hvol_le
  have hmean_f : (∫ x, f x ∂(cubeProb n)) = volFrac K := by
    rw [integral_indicator_const _ hKm, smul_eq_mul, mul_one]
    unfold cubeProb volFrac vol
    rw [Measure.real, Measure.smul_apply, Measure.restrict_apply hKm, inter_eq_left.mpr hK_sub,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      div_eq_mul_inv, mul_comm]
    rfl
  have htr_f : (∫ x, totalScore x * (1 - f x) ∂(cubeProb n)) = missingTrace K := by
    have hfun : (fun x : Space n => totalScore x * (1 - f x)) =
        fun x => ∑ i : Fin n, Kᶜ.indicator (coordScore i) x := by
      ext x; by_cases hx : x ∈ K <;> simp [f, hx, totalScore]
    rw [hfun, integral_finset_sum_local Finset.univ (fun i x => Kᶜ.indicator (coordScore i) x)]
    · rfl
    · intro i _
      refine Integrable.of_bound
        (((by unfold coordScore; fun_prop : Continuous (coordScore i)).aestronglyMeasurable).indicator hKm.compl)
        2 ((ae_cubeProb_mem n).mono fun x hx => ?_)
      by_cases hxK : x ∈ Kᶜ
      · rw [indicator_of_mem hxK, Real.norm_eq_abs]
        have hx1 : |x i| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi n ▸ hx) i (mem_univ i))
        have hx2 : (x i) ^ 2 ≤ 1 := by nlinarith [sq_abs (x i), abs_nonneg (x i)]
        unfold coordScore; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i)]
      · rw [indicator_of_notMem hxK]; simp
  have hL1_f : (∫ x, |f x - volFrac K| ∂(cubeProb n)) = 2 * volFrac K * (1 - volFrac K) := by
    have hfun : (fun x : Space n => |f x - volFrac K|) =
        fun x => K.indicator (fun _ => 1 - volFrac K) x + Kᶜ.indicator (fun _ => volFrac K) x := by
      ext x; by_cases hx : x ∈ K
      · simp [f, hx, abs_of_nonneg (by linarith : 0 ≤ 1 - volFrac K)]
      · simp [f, hx, abs_of_nonneg hp_pos.le]
    have hcpK : (cubeProb n).real K = volFrac K := by
      rw [← hmean_f, integral_indicator_const _ hKm, smul_eq_mul, mul_one]
    have hcpKc : (cubeProb n).real Kᶜ = 1 - volFrac K := by
      have := measureReal_compl (μ := cubeProb n) hKm
      simpa [hcpK] using this
    rw [hfun, integral_add ((integrable_const _).indicator hKm) ((integrable_const _).indicator hKm.compl),
      integral_indicator_const _ hKm, integral_indicator_const _ hKm.compl, smul_eq_mul, smul_eq_mul,
      hcpK, hcpKc]
    ring
  have hbound := (hind n B hB_card f hfm hfbd hf_inv hflc (volFrac K) hp_pos).2
  rw [hmean_f, htr_f, hL1_f, sub_self, abs_zero, mul_zero, add_zero] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ c₁ * volFrac K / 6)
  have hsimp_r : (c₁ * volFrac K / 6) * (6 / (c₁ * volFrac K) * missingTrace K) = missingTrace K := by
    field_simp [hc₁0.ne', hp_pos.ne']
  have hsimp_l : (c₁ * volFrac K / 6) * (2 * volFrac K * (1 - volFrac K)) =
      c₁ / 3 * volFrac K ^ 2 * (1 - volFrac K) := by ring
  linarith

end CubeTV.Proofs.BlockCondition
