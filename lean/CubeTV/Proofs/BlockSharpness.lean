-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.Foundations

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.BlockSharpness

private lemma diagStrip_vol_and_sq (h : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    let K : Set (Space 2) := {x ∈ cube 2 | |x 0 - x 1| ≤ h}
    vol K = 4 * h - h ^ 2 ∧
    (∫ x in K, sqNorm x) = (8 / 3 : ℝ) * h - 2 * h ^ 2 + (4 / 3 : ℝ) * h ^ 3 - (1 / 3 : ℝ) * h ^ 4 := by
  intro K
  let e : Space 2 ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-1 : ℝ) 1 ∧ |p.1 - p.2| ≤ h}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1} := isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} := isClosed_Icc.preimage continuous_snd
    have h3 : IsClosed {p : ℝ × ℝ | |p.1 - p.2| ≤ h} :=
      isClosed_le ((continuous_fst.sub continuous_snd).abs) continuous_const
    exact h1.inter (h2.inter h3)
  have hS_compact : IsCompact S := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      hS_closed ?_
    rintro ⟨x, y⟩ ⟨hx, hy, _⟩; exact ⟨hx, hy⟩
  have hSm : MeasurableSet S := hS_closed.measurableSet
  have hK_pre : K = e ⁻¹' S := by
    ext x
    simp only [K, S, e, mem_ofPred_eq, mem_preimage, MeasurableEquiv.finTwoArrow_apply,
      Witnesses.cube_eq_pi, mem_univ_pi]
    constructor
    · rintro ⟨hx, hdiff⟩; exact ⟨hx 0, hx 1, hdiff⟩
    · rintro ⟨h0, h1, hdiff⟩
      refine ⟨fun i => ?_, hdiff⟩
      fin_cases i
      · exact h0
      · exact h1
  have hKm : MeasurableSet K := hK_pre ▸ hSm.preimage e.measurable
  have hslice_eq : ∀ x ∈ Icc (-1 : ℝ) 1,
      {y : ℝ | (x, y) ∈ S} = Icc (max (-1 : ℝ) (x - h)) (min 1 (x + h)) := by
    intro x hx; ext y
    simp only [S, mem_ofPred_eq, mem_Icc, abs_le, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨_, ⟨hy1, hy2⟩, hd1, hd2⟩; exact ⟨⟨hy1, by linarith⟩, ⟨hy2, by linarith⟩⟩
    · rintro ⟨⟨hy1, hd2⟩, ⟨hy2, hd1⟩⟩; exact ⟨hx, ⟨hy1, hy2⟩, by linarith, by linarith⟩
  have hslice_le : ∀ x ∈ Icc (-1 : ℝ) 1, max (-1 : ℝ) (x - h) ≤ min 1 (x + h) := by
    intro x hx
    simp only [max_le_iff, le_min_iff]
    exact ⟨⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩,
      ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩⟩
  let L : ℝ → ℝ := fun x => min 1 (x + h) - max (-1 : ℝ) (x - h)
  have hL_cont : Continuous L :=
    (continuous_const.min (continuous_id.add continuous_const)).sub
      (continuous_const.max (continuous_id.sub continuous_const))
  have hL_int : ∀ (f : ℝ → ℝ), Continuous f →
      (∫ p in S, f p.1) = ∫ x in (-1 : ℝ)..1, f x * L x := by
    intro f hf
    rw [← integral_indicator hSm]
    have hintS : Integrable (S.indicator (fun p : ℝ × ℝ => f p.1)) volume := by
      rw [integrable_indicator_iff hSm]
      exact (hf.comp continuous_fst).continuousOn.integrableOn_compact hS_compact
    rw [Measure.volume_eq_prod, integral_prod _ hintS]
    have hinner : ∀ x : ℝ, (∫ y : ℝ, S.indicator (fun p : ℝ × ℝ => f p.1) (x, y)) =
        (Icc (-1 : ℝ) 1).indicator (fun t => f t * L t) x := by
      intro x
      by_cases hx : x ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hx]
        have hfun : (fun y : ℝ => S.indicator (fun p : ℝ × ℝ => f p.1) (x, y)) =
            (Icc (max (-1 : ℝ) (x - h)) (min 1 (x + h))).indicator (fun _ => f x) := by
          ext y
          by_cases hy : (x, y) ∈ S
          · have hy' : y ∈ Icc (max (-1 : ℝ) (x - h)) (min 1 (x + h)) := by
              rw [← hslice_eq x hx]; exact hy
            simp [hy, hy']
          · have hy' : y ∉ Icc (max (-1 : ℝ) (x - h)) (min 1 (x + h)) := by
              rw [← hslice_eq x hx]; exact hy
            simp [hy, hy']
        rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc_of_le (hslice_le x hx), mul_comm]
      · rw [indicator_of_notMem hx]
        have hzero : (fun y : ℝ => S.indicator (fun p : ℝ × ℝ => f p.1) (x, y)) = 0 := by
          ext y
          have hnot : (x, y) ∉ S := fun hmem => hx hmem.1
          simp [hnot]
        simp [hzero]
    simp_rw [hinner]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsplit : ∀ (f : ℝ → ℝ), Continuous f →
      (∫ x in (-1 : ℝ)..1, f x * L x) =
        (∫ x in (-1 : ℝ)..(-1 + h), f x * (x + h + 1)) +
        (∫ x in (-1 + h)..(1 - h), f x * (2 * h)) +
        (∫ x in (1 - h)..1, f x * (1 + h - x)) := by
    intro f hf
    have hci : IntervalIntegrable (fun x => f x * L x) volume (-1) (-1 + h) :=
      (hf.mul hL_cont).intervalIntegrable _ _
    have hcm : IntervalIntegrable (fun x => f x * L x) volume (-1 + h) (1 - h) :=
      (hf.mul hL_cont).intervalIntegrable _ _
    have hcr : IntervalIntegrable (fun x => f x * L x) volume (1 - h) 1 :=
      (hf.mul hL_cont).intervalIntegrable _ _
    have h12 : (∫ x in (-1 : ℝ)..(1 - h), f x * L x) =
        (∫ x in (-1 : ℝ)..(-1 + h), f x * L x) + ∫ x in (-1 + h)..(1 - h), f x * L x :=
      (intervalIntegral.integral_add_adjacent_intervals hci hcm).symm
    have h13 : (∫ x in (-1 : ℝ)..1, f x * L x) =
        (∫ x in (-1 : ℝ)..(1 - h), f x * L x) + ∫ x in (1 - h)..1, f x * L x :=
      (intervalIntegral.integral_add_adjacent_intervals (hci.trans hcm) hcr).symm
    rw [h13, h12]
    congr 1
    · congr 1
      · refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by linarith)] at hx
        simp only [L]
        rw [min_eq_right (by linarith [hx.2]), max_eq_left (by linarith [hx.2])]
        ring
      · refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by linarith)] at hx
        simp only [L]
        rw [min_eq_right (by linarith [hx.2]), max_eq_right (by linarith [hx.1])]
        ring
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      simp only [L]
      rw [min_eq_left (by linarith [hx.1]), max_eq_right (by linarith [hx.1])]
      ring
  have hvolS : volume.real S = 4 * h - h ^ 2 := by
    have h1 : volume.real S = ∫ p in S, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [h1, hL_int (fun _ => 1) continuous_const, hsplit (fun _ => 1) continuous_const]
    have hI1 : (∫ x in (-1 : ℝ)..(-1 + h), (1 : ℝ) * (x + h + 1)) = 3 / 2 * h ^ 2 := by
      simp_rw [one_mul]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous fun x : ℝ => x + h).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_add ((by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      simp [integral_id, intervalIntegral.integral_const]; ring
    have hI2 : (∫ x in (-1 + h)..(1 - h), (1 : ℝ) * (2 * h)) = 4 * h - 4 * h ^ 2 := by
      simp [intervalIntegral.integral_const]; ring
    have hI3 : (∫ x in (1 - h)..1, (1 : ℝ) * (1 + h - x)) = 3 / 2 * h ^ 2 := by
      simp_rw [one_mul]
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable _ _)]
      simp [integral_id, intervalIntegral.integral_const]; ring
    rw [hI1, hI2, hI3]; ring
  have hvolK : vol K = 4 * h - h ^ 2 := by
    unfold vol
    rw [Measure.real, hK_pre, hmp.measure_preimage hSm.nullMeasurableSet]
    exact hvolS
  have hsq1 : (∫ p in S, p.1 ^ 2) = (4 / 3 : ℝ) * h - h ^ 2 + (2 / 3 : ℝ) * h ^ 3 - (1 / 6 : ℝ) * h ^ 4 := by
    rw [hL_int (fun x => x ^ 2) (continuous_pow 2), hsplit (fun x => x ^ 2) (continuous_pow 2)]
    have hI1 : (∫ x in (-1 : ℝ)..(-1 + h), x ^ 2 * (x + h + 1)) =
        (3 / 2 : ℝ) * h ^ 2 - (5 / 3 : ℝ) * h ^ 3 + (7 / 12 : ℝ) * h ^ 4 := by
      have hrew : (fun x : ℝ => x ^ 2 * (x + h + 1)) = fun x => x ^ 3 + (h + 1) * x ^ 2 := by
        ext x; ring
      rw [hrew, intervalIntegral.integral_add ((continuous_pow 3).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ => (h + 1) * x ^ 2).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      ring
    have hI2 : (∫ x in (-1 + h)..(1 - h), x ^ 2 * (2 * h)) =
        (4 / 3 : ℝ) * h - 4 * h ^ 2 + 4 * h ^ 3 - (4 / 3 : ℝ) * h ^ 4 := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      ring
    have hI3 : (∫ x in (1 - h)..1, x ^ 2 * (1 + h - x)) =
        (3 / 2 : ℝ) * h ^ 2 - (5 / 3 : ℝ) * h ^ 3 + (7 / 12 : ℝ) * h ^ 4 := by
      have hrew : (fun x : ℝ => x ^ 2 * (1 + h - x)) = fun x => (1 + h) * x ^ 2 - x ^ 3 := by
        ext x; ring
      rw [hrew, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => (1 + h) * x ^ 2).intervalIntegrable _ _)
        ((continuous_pow 3).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      ring
    rw [hI1, hI2, hI3]; ring
  have hsq2 : (∫ p in S, p.2 ^ 2) = ∫ p in S, p.1 ^ 2 := by
    have hswap : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    have hSswap : Prod.swap ⁻¹' S = S := by
      ext ⟨x, y⟩
      simp only [S, mem_preimage, Prod.swap_prod_mk, mem_ofPred_eq, abs_sub_comm]
      tauto
    rw [← integral_indicator hSm, ← integral_indicator hSm,
      ← hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (S.indicator fun p : ℝ × ℝ => p.1 ^ 2)]
    congr 1; ext ⟨x, y⟩
    have hm : (y, x) ∈ S ↔ (x, y) ∈ S := by
      change (x, y) ∈ Prod.swap ⁻¹' S ↔ (x, y) ∈ S; rw [hSswap]
    by_cases hxy : (x, y) ∈ S <;> simp [hxy, hm]
  have hsqK : (∫ x in K, sqNorm x) = (∫ p in S, p.1 ^ 2) + (∫ p in S, p.2 ^ 2) := by
    rw [← integral_indicator hKm]
    have hrew : K.indicator (sqNorm (n := 2)) =
        fun x => S.indicator (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (e x) := by
      ext x
      have hx : x ∈ K ↔ e x ∈ S := by rw [hK_pre]; rfl
      by_cases hmem : x ∈ K
      · rw [indicator_of_mem hmem, indicator_of_mem (hx.mp hmem)]
        simp [sqNorm, Fin.sum_univ_two, e]
      · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hx.mpr hmem)]
    rw [hrew, hmp.integral_comp e.measurableEmbedding (S.indicator fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2),
      integral_indicator hSm,
      integral_add
        ((by fun_prop : Continuous fun p : ℝ × ℝ => p.1 ^ 2).continuousOn.integrableOn_compact hS_compact)
        ((by fun_prop : Continuous fun p : ℝ × ℝ => p.2 ^ 2).continuousOn.integrableOn_compact hS_compact)]
  refine ⟨hvolK, ?_⟩
  rw [hsqK, hsq2, hsq1]; ring

/-- **Theorem 1.5 Part 2 (§13 sharpness example).** -/
theorem theorem_1_5_sharpness :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ), 2 ≤ r → ∀ (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (_ : 1 ≤ n) (B : Finpartition (Finset.univ : Finset (Fin n)))
          (K : Set (Space n)),
          (∀ b ∈ B.parts, b.card ≤ r) ∧ ConvexBody K ∧ K ⊆ cube n ∧ BlockInvariant B K ∧
          0 < volFrac K ∧ volFrac K < ε ∧ missingTrace K ≤ C * (volFrac K) ^ 2 := by
  refine ⟨4, by norm_num, fun r hr ε hε => ?_⟩
  let h : ℝ := min (1 / 2) (ε / 2)
  have hh0 : 0 < h := lt_min (by norm_num) (half_pos hε)
  have hh1 : h ≤ 1 / 2 := min_le_left _ _
  have hhε : h < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  let B : Finpartition (Finset.univ : Finset (Fin 2)) :=
    Finpartition.indiscrete (by decide : (Finset.univ : Finset (Fin 2)) ≠ ⊥)
  let K : Set (Space 2) := {x ∈ cube 2 | |x 0 - x 1| ≤ h}
  have hK_sub : K ⊆ cube 2 := fun _ hx => hx.1
  have hK_closed : IsClosed K :=
    (Witnesses.cube_symmBody 2).compact.isClosed.inter
      (isClosed_le (((continuous_apply 0).sub (continuous_apply 1)).abs) continuous_const)
  have hK_body : ConvexBody K := by
    refine ⟨IsCompact.of_isClosed_subset (Witnesses.cube_symmBody 2).compact hK_closed hK_sub, ?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨(Witnesses.cube_symmBody 2).convex hx.1 hy.1 ha hb hab, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlin : (a * x 0 + b * y 0) - (a * x 1 + b * y 1) = a * (x 0 - x 1) + b * (y 0 - y 1) := by
        ring
      rw [hlin]
      calc |a * (x 0 - x 1) + b * (y 0 - y 1)|
          ≤ |a * (x 0 - x 1)| + |b * (y 0 - y 1)| := abs_add_le _ _
        _ = a * |x 0 - x 1| + b * |y 0 - y 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * h + b * h := by nlinarith [hx.2, hy.2]
        _ = h := by nlinarith
    · refine ⟨0, ?_⟩
      have hopen : IsOpen ({x : Space 2 | x ∈ interior (cube 2) ∧ |x 0 - x 1| < h}) :=
        isOpen_interior.inter (isOpen_lt (((continuous_apply 0).sub (continuous_apply 1)).abs)
          continuous_const)
      have hsub : {x : Space 2 | x ∈ interior (cube 2) ∧ |x 0 - x 1| < h} ⊆ K :=
        fun x hx => ⟨interior_subset hx.1, hx.2.le⟩
      refine interior_maximal hsub hopen ⟨?_, by simpa using hh0⟩
      have hopenQ : IsOpen (Set.univ.pi fun _ : Fin 2 => Ioo (-1 : ℝ) 1) :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
      have hsubQ : (Set.univ.pi fun _ : Fin 2 => Ioo (-1 : ℝ) 1) ⊆ cube 2 := by
        intro x hx; rw [Witnesses.cube_eq_pi]; intro i _; exact Ioo_subset_Icc_self (hx i (mem_univ i))
      exact interior_maximal hsubQ hopenQ (fun _ _ => by simp only [Pi.zero_apply]; norm_num)
  have hB_card : ∀ b ∈ B.parts, b.card ≤ r := by
    intro b hb
    have hbeq : b = Finset.univ := Finset.mem_singleton.mp hb
    subst hbeq; simp; omega
  have hB_inv : BlockInvariant B K := by
    intro b hb x hx
    have hbeq : b = Finset.univ := Finset.mem_singleton.mp hb
    subst hbeq
    have hneg : blockNeg (Finset.univ : Finset (Fin 2)) x = -x := by
      ext i; simp [blockNeg]
    rw [hneg]
    refine ⟨(Witnesses.cube_symmBody 2).symm x hx.1, ?_⟩
    have : (-x) 0 - (-x) 1 = -(x 0 - x 1) := by simp; ring
    rw [this, abs_neg]; exact hx.2
  obtain ⟨hvolK, hsqK⟩ := diagStrip_vol_and_sq h hh0 hh1
  have hvolFrac : volFrac K = h - h ^ 2 / 4 := by
    rw [volFrac, hvolK]; norm_num; ring
  have hp_pos : 0 < volFrac K := by rw [hvolFrac]; nlinarith
  have hp_lt : volFrac K < ε := by rw [hvolFrac]; nlinarith
  have hmean : meanSqRadius K = (∫ x in K, sqNorm x) / vol K := by
    rw [meanSqRadius]
    have hfun : (fun x => sqNorm x * unif K x) =
        K.indicator (fun x => sqNorm x * (vol K)⁻¹) := by
      ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
    rw [hfun, integral_indicator hK_closed.measurableSet, integral_mul_const, div_eq_mul_inv]
  have htrace : missingTrace K = h ^ 2 - h ^ 3 + h ^ 4 / 4 := by
    rw [missingTrace_eq_volFrac_mul hK_body hK_sub, hmean, volFrac]
    have hvne : vol K ≠ 0 := hK_body.vol_pos.ne'
    have hsimp : vol K / (2 : ℝ) ^ 2 * ((2 : ℝ) - 3 * ((∫ x in K, sqNorm x) / vol K)) =
        (2 * vol K - 3 * ∫ x in K, sqNorm x) / 4 := by
      field_simp [hvne]; ring
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hsimp, hvolK, hsqK]
    ring
  have hbound : missingTrace K ≤ 4 * (volFrac K) ^ 2 := by
    rw [htrace, hvolFrac]
    nlinarith [sq_nonneg h, sq_nonneg (h - 1 / 2)]
  exact ⟨2, by omega, B, K, hB_card, hK_body, hK_sub, hB_inv, hp_pos, hp_lt, hbound⟩

end CubeTV.Proofs.BlockSharpness
