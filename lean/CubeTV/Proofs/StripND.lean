-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.Strip1D
public import CubeTV.Proofs.LinearInvariance
public import CubeTV.Brunn.PDEFoundation.FunctionalInequalities.BrunnMinkowski.Core

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeTV.Proofs.StripND

/-!
# Theorem 1.4 (`th:strip`, §12)

Sharp coordinate-strip maximizer of mean squared radius among unconditional convex bodies
`K ⊆ Q_n`, proved by induction on `n ≥ 1` using `Strip1D.strip_1d_ineq` and Prékopa–Leindler.
-/

/-- An unconditional convex body contains `0` in its interior. -/
private lemma zero_mem_interior_of_unconditional {n : ℕ} {K : Set (Space n)}
    (hK : ConvexBody K) (hU : Unconditional K) : (0 : Space n) ∈ interior K := by
  have hsymm : ∀ x ∈ K, -x ∈ K := by
    intro x hx
    -- Negate coordinates one by one using Unconditional
    have hstep : ∀ (s : Finset (Fin n)), (fun i => if i ∈ s then -x i else x i) ∈ K := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hx
      | @insert a t ha ih =>
        have h1 := hU a _ ih
        convert h1 using 1
        ext j
        by_cases hja : j = a
        · subst hja; simp [coordReflect, ha]
        · simp [coordReflect, hja]
    have hall := hstep Finset.univ
    convert hall using 1
    ext i; simp
  obtain ⟨x₀, hx₀⟩ := hK.interiorNonempty
  have hneg_in : -x₀ ∈ interior K := by
    have hopen : IsOpen (Neg.neg ⁻¹' interior K) := isOpen_interior.preimage continuous_neg
    have hsub : Neg.neg ⁻¹' interior K ⊆ K := fun y hy => by
      have : -y ∈ K := interior_subset hy
      simpa using hsymm (-y) this
    have hmem : -x₀ ∈ Neg.neg ⁻¹' interior K := by simpa using hx₀
    exact interior_maximal hsub hopen hmem
  have hconv_int : Convex ℝ (interior K) := hK.convex.interior
  have hmid := hconv_int hx₀ hneg_in (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hzero : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) = 0 := by ext i; simp
  rwa [hzero] at hmid

/-- A compact convex body equals the closure of its interior. -/
private lemma convexBody_eq_closure_interior {n : ℕ} {K : Set (Space n)} (hK : ConvexBody K) :
    K = closure (interior K) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨x₀, hx₀⟩ := hK.interiorNonempty
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k : ℕ => (1 - (1 / ((k : ℝ) + 2))) • x + (1 / ((k : ℝ) + 2)) • x₀, fun k => ?_, ?_⟩
    · have ht0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have ht1 : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      -- Open neighborhood of (1-t)•x + t•x₀ inside K: translate and scale interior K!
      have hopen : IsOpen ((fun y : Space n => (1 - 1 / ((k : ℝ) + 2)) • x + (1 / ((k : ℝ) + 2)) • y) ''
          interior K) := by
        let e : Space n ≃ₜ Space n :=
          (Homeomorph.smulOfNeZero (1 / ((k : ℝ) + 2)) ht0.ne').trans
            (Homeomorph.addLeft ((1 - 1 / ((k : ℝ) + 2)) • x))
        have heq : (fun y : Space n => (1 - 1 / ((k : ℝ) + 2)) • x + (1 / ((k : ℝ) + 2)) • y) = ⇑e := by
          ext y; simp [e]
        rw [heq]
        exact e.isOpenMap _ isOpen_interior
      have hsub : ((fun y : Space n => (1 - 1 / ((k : ℝ) + 2)) • x + (1 / ((k : ℝ) + 2)) • y) ''
          interior K) ⊆ K := by
        rintro _ ⟨y, hy, rfl⟩
        exact hK.convex hx (interior_subset hy) (by linarith) ht0.le (by ring)
      exact interior_maximal hsub hopen ⟨x₀, hx₀, rfl⟩
    · have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        refine (this.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      have h1 : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) • x + (1 / ((k : ℝ) + 2)) • x₀) atTop
          (𝓝 ((1 - 0 : ℝ) • x + (0 : ℝ) • x₀)) :=
        ((tendsto_const_nhds.sub h0).smul_const x).add (h0.smul_const x₀)
      simpa using h1
  · exact hK.compact.isClosed.closure_subset_iff.mpr interior_subset

/-- If `K₂ ⊆ K₁` are convex bodies of the same volume, then `K₂ = K₁`. -/
private lemma eq_of_subset_of_vol_eq {n : ℕ} {K₁ K₂ : Set (Space n)}
    (hK₁ : ConvexBody K₁) (hK₂ : ConvexBody K₂) (hsub : K₂ ⊆ K₁) (hvol : vol K₂ = vol K₁) :
    K₂ = K₁ := by
  have hint_sub : interior K₁ ⊆ K₂ := by
    intro x hx
    by_contra hnot
    have hopen : IsOpen (interior K₁ \ K₂) := isOpen_interior.sdiff hK₂.compact.isClosed
    have hne : (interior K₁ \ K₂).Nonempty := ⟨x, hx, hnot⟩
    have hpos : 0 < volume (interior K₁ \ K₂) := hopen.measure_pos volume hne
    have hdisj : Disjoint K₂ (interior K₁ \ K₂) := disjoint_sdiff_self_right
    have hunion : K₂ ∪ (interior K₁ \ K₂) ⊆ K₁ :=
      union_subset hsub (Subset.trans sdiff_subset interior_subset)
    have hle := measure_mono (μ := volume) hunion
    rw [measure_union hdisj hopen.measurableSet] at hle
    have hfin1 : volume K₁ ≠ ⊤ := hK₁.compact.measure_lt_top.ne
    have hfin2 : volume K₂ ≠ ⊤ := hK₂.compact.measure_lt_top.ne
    have heq_vol : volume K₂ = volume K₁ := by
      have : (volume K₂).toReal = (volume K₁).toReal := hvol
      exact (ENNReal.toReal_eq_toReal_iff' hfin2 hfin1).mp this
    rw [heq_vol] at hle
    have h0 : volume (interior K₁ \ K₂) = 0 := by
      have hle' : volume K₁ + volume (interior K₁ \ K₂) ≤ volume K₁ + 0 := by simpa using hle
      exact le_antisymm ((ENNReal.add_le_add_iff_left hfin1).mp hle') bot_le
    exact hpos.ne' h0
  apply Subset.antisymm hsub
  rw [convexBody_eq_closure_interior hK₁]
  exact hK₂.compact.isClosed.closure_subset_iff.mpr hint_sub

/-- Coordinate strip `coordStrip i p` (for `0 < p ≤ 1`) has exact `volFrac`, `meanSqRadius`, and `missingTrace`. -/
private lemma coordStrip_stats {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    volFrac (coordStrip i p) = p ∧
    3 * meanSqRadius (coordStrip i p) = (n : ℝ) - 1 + p ^ 2 ∧
    missingTrace (coordStrip i p) = p * (1 - p ^ 2) := by
  -- Use MeasurableEquiv.piFinSuccAbove to split off coordinate i!
  -- Wait: for general i : Fin n with n = m + 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let e : Space (m + 1) ≃ᵐ ℝ × Space m := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  let S : Set (ℝ × Space m) := Icc (-p) p ×ˢ cube m
  have hSm : MeasurableSet S := measurableSet_Icc.prod (Witnesses.cube_symmBody m).compact.isClosed.measurableSet
  have he_apply : ∀ x : Space (m + 1), e x = (x i, fun j => x (i.succAbove j)) := fun x => by
    simp only [e, MeasurableEquiv.piFinSuccAbove_apply]; rfl
  have hpre : coordStrip i p = e ⁻¹' S := by
    ext x
    simp only [coordStrip, S, mem_ofPred_eq, mem_preimage, he_apply, mem_prod, mem_Icc,
      Witnesses.cube_eq_pi, mem_univ_pi, abs_le]
    constructor
    · rintro ⟨hx, hxi1, hxi2⟩
      exact ⟨⟨hxi1, hxi2⟩, fun j => hx (i.succAbove j)⟩
    · rintro ⟨⟨hxi1, hxi2⟩, hrest⟩
      refine ⟨fun k => ?_, hxi1, hxi2⟩
      by_cases hki : k = i
      · subst hki; exact ⟨by linarith [hxi1, hp1], by linarith [hxi2, hp1]⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        exact hrest j
  have hvol_cube_m : volume.real (cube m) = (2 : ℝ) ^ m := by
    have := Witnesses.vol_cube m; exact this
  have hvol_strip : vol (coordStrip i p) = 2 * p * (2 : ℝ) ^ m := by
    unfold vol
    rw [Measure.real, hpre, hmp.measure_preimage hSm.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    change volume.real (Icc (-p) p) * volume.real (cube m) = 2 * p * (2 : ℝ) ^ m
    rw [Real.volume_real_Icc_of_le (by linarith), hvol_cube_m]; ring
  have hvf : volFrac (coordStrip i p) = p := by
    rw [volFrac, hvol_strip, pow_succ]
    have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2ne]
  -- Now compute ∫_{coordStrip i p} sqNorm x
  have hstrip_body : ConvexBody (coordStrip i p) := by
    have hclosed : IsClosed (coordStrip i p) :=
      (Witnesses.cube_symmBody (m + 1)).compact.isClosed.inter
        (isClosed_le (continuous_apply i).abs continuous_const)
    refine ⟨IsCompact.of_isClosed_subset (Witnesses.cube_symmBody (m + 1)).compact hclosed
      (fun _ hx => hx.1), ?_, ?_⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨(Witnesses.cube_symmBody (m + 1)).convex hx.1 hy.1 ha hb hab, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
        _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * p + b * p := by nlinarith [hx.2, hy.2]
        _ = p := by nlinarith
    · refine ⟨0, ?_⟩
      have hopen : IsOpen ({x : Space (m + 1) | x ∈ interior (cube (m + 1)) ∧ |x i| < p}) :=
        isOpen_interior.inter (isOpen_lt (continuous_apply i).abs continuous_const)
      have hsub : {x : Space (m + 1) | x ∈ interior (cube (m + 1)) ∧ |x i| < p} ⊆ coordStrip i p :=
        fun x hx => ⟨interior_subset hx.1, hx.2.le⟩
      refine interior_maximal hsub hopen ⟨?_, by simpa using hp0⟩
      have hopenQ : IsOpen (Set.univ.pi fun _ : Fin (m + 1) => Ioo (-1 : ℝ) 1) :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
      have hsubQ : (Set.univ.pi fun _ : Fin (m + 1) => Ioo (-1 : ℝ) 1) ⊆ cube (m + 1) := by
        intro x hx; rw [Witnesses.cube_eq_pi]; intro j _; exact Ioo_subset_Icc_self (hx j (mem_univ j))
      exact interior_maximal hsubQ hopenQ (fun _ _ => by simp only [Pi.zero_apply]; norm_num)
  have hsq_cube_m : (∫ y in cube m, sqNorm y) = (m : ℝ) * (2 : ℝ) ^ m / 3 := by
    -- Each coordinate j of cube m has ∫_{cube m} y_j^2 = (2^m) / 3
    have hcoord : ∀ j : Fin m, (∫ y in cube m, (y j) ^ 2) = (2 : ℝ) ^ m / 3 := by
      intro j
      have h1 := CubeTV.cov_cube m
      -- Extract diagonal entry (j, j) of cov (unif (cube m)) = (1/3) * 1!
      have hjj : cov (unif (cube m)) j j = 1 / 3 := by rw [h1]; simp [Matrix.one_apply]
      unfold cov at hjj
      simp only [Matrix.of_apply] at hjj
      have hfun : (fun y : Space m => y j * y j * unif (cube m) y) =
          (cube m).indicator (fun y => (y j) ^ 2 * (vol (cube m))⁻¹) := by
        ext y; by_cases hy : y ∈ cube m <;> simp [unif, hy, sq]
      rw [hfun, integral_indicator (Witnesses.cube_symmBody m).compact.isClosed.measurableSet,
        integral_mul_const] at hjj
      have hvm : vol (cube m) = (2 : ℝ) ^ m := Witnesses.vol_cube m
      rw [hvm] at hjj
      have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2ne] at hjj ⊢; linarith
    have hsum : (∫ y in cube m, sqNorm y) = ∑ j : Fin m, ∫ y in cube m, (y j) ^ 2 := by
      unfold sqNorm
      have hind : ∀ s : Finset (Fin m), (∫ y in cube m, ∑ j ∈ s, (y j) ^ 2) =
          ∑ j ∈ s, ∫ y in cube m, (y j) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          have h1 : IntegrableOn (fun y : Space m => (y a) ^ 2) (cube m) volume :=
            ((continuous_apply a).pow 2).continuousOn.integrableOn_compact (Witnesses.cube_symmBody m).compact
          have h2 : IntegrableOn (fun y : Space m => ∑ j ∈ t, (y j) ^ 2) (cube m) volume :=
            (by fun_prop : Continuous fun y : Space m => ∑ j ∈ t, (y j) ^ 2).continuousOn.integrableOn_compact
              (Witnesses.cube_symmBody m).compact
          rw [integral_add h1 h2, ih]
      exact hind Finset.univ
    rw [hsum]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsq_strip : (∫ x in coordStrip i p, sqNorm x) =
      (2 * p ^ 3 / 3 + (m : ℝ) * 2 * p / 3) * (2 : ℝ) ^ m := by
    have hKm : MeasurableSet (coordStrip i p) := hstrip_body.compact.isClosed.measurableSet
    rw [← integral_indicator hKm]
    have hrew : (coordStrip i p).indicator (sqNorm (n := m + 1)) =
        fun x => S.indicator (fun q : ℝ × Space m => q.1 ^ 2 + sqNorm q.2) (e x) := by
      ext x
      have hx : x ∈ coordStrip i p ↔ e x ∈ S := by rw [hpre]; rfl
      by_cases hmem : x ∈ coordStrip i p
      · rw [indicator_of_mem hmem, indicator_of_mem (hx.mp hmem)]
        simp only [sqNorm, e, MeasurableEquiv.piFinSuccAbove_apply]
        exact Fin.sum_univ_succAbove (fun k => (x k) ^ 2) i
      · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hx.mpr hmem)]
    rw [hrew, hmp.integral_comp e.measurableEmbedding (S.indicator fun q : ℝ × Space m => q.1 ^ 2 + sqNorm q.2),
      integral_indicator hSm, Measure.volume_eq_prod]
    have hS_comp : IsCompact S := isCompact_Icc.prod (Witnesses.cube_symmBody m).compact
    have hint1 : IntegrableOn (fun q : ℝ × Space m => q.1 ^ 2) S (volume.prod volume) :=
      (by fun_prop : Continuous fun q : ℝ × Space m => q.1 ^ 2).continuousOn.integrableOn_compact hS_comp
    have hint2 : IntegrableOn (fun q : ℝ × Space m => sqNorm q.2) S (volume.prod volume) :=
      (by unfold sqNorm; fun_prop : Continuous fun q : ℝ × Space m => sqNorm q.2).continuousOn.integrableOn_compact hS_comp
    rw [integral_add hint1 hint2]
    have hp1 : (∫ q in S, q.1 ^ 2 ∂(volume.prod volume)) = (2 * p ^ 3 / 3) * (2 : ℝ) ^ m := by
      have hf1 : (fun q : ℝ × Space m => q.1 ^ 2) = fun q => q.1 ^ 2 * (1 : ℝ) := by ext q; ring
      rw [hf1, setIntegral_prod_mul (f := fun t : ℝ => t ^ 2) (g := fun _ : Space m => (1 : ℝ))]
      have hI : (∫ t in Icc (-p) p, t ^ 2) = 2 * p ^ 3 / 3 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_pow]; ring
      rw [hI, setIntegral_const, smul_eq_mul, mul_one, show volume.real (cube m) = (2 : ℝ) ^ m from hvol_cube_m]
    have hp2 : (∫ q in S, sqNorm q.2 ∂(volume.prod volume)) = (2 * p) * ((m : ℝ) * (2 : ℝ) ^ m / 3) := by
      have hf2 : (fun q : ℝ × Space m => sqNorm q.2) = fun q => (1 : ℝ) * sqNorm q.2 := by ext q; ring
      rw [hf2, setIntegral_prod_mul (f := fun _ : ℝ => (1 : ℝ)) (g := fun y : Space m => sqNorm y)]
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith), hsq_cube_m]; ring
    rw [hp1, hp2]; ring
  have hmean : 3 * meanSqRadius (coordStrip i p) = ((m + 1 : ℕ) : ℝ) - 1 + p ^ 2 := by
    have hm_eq : meanSqRadius (coordStrip i p) = (∫ x in coordStrip i p, sqNorm x) / vol (coordStrip i p) := by
      rw [meanSqRadius]
      have hfun : (fun x => sqNorm x * unif (coordStrip i p) x) =
          (coordStrip i p).indicator (fun x => sqNorm x * (vol (coordStrip i p))⁻¹) := by
        ext x; by_cases hx : x ∈ coordStrip i p <;> simp [unif, hx]
      rw [hfun, integral_indicator hstrip_body.compact.isClosed.measurableSet, integral_mul_const, div_eq_mul_inv]
    rw [hm_eq, hsq_strip, hvol_strip]
    have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    push_cast; field_simp [hp0.ne', h2ne]; ring
  have htr : missingTrace (coordStrip i p) = p * (1 - p ^ 2) := by
    rw [missingTrace_eq_volFrac_mul hstrip_body (fun _ hx => hx.1), hvf, hmean]
    push_cast; ring
  exact ⟨hvf, hmean, htr⟩

/-- Core inductive statement: for all `n ≥ 1` and unconditional convex body `K ⊆ Q_n`,
`3 * meanSqRadius K ≤ n - 1 + (volFrac K)^2`, with equality iff `∃ i, K = coordStrip i (volFrac K)`. -/
private lemma strip_induction :
    ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), ConvexBody K → K ⊆ cube n → Unconditional K →
      3 * meanSqRadius K ≤ (n : ℝ) - 1 + (volFrac K) ^ 2 ∧
      (3 * meanSqRadius K = (n : ℝ) - 1 + (volFrac K) ^ 2 ↔
        ∃ i : Fin n, K = coordStrip i (volFrac K)) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ K hK hK_sub hU
    have hp_pos : 0 < volFrac K := div_pos hK.vol_pos (by positivity)
    have hp_le1 : volFrac K ≤ 1 := by
      rw [volFrac, div_le_one (by positivity)]
      have := measure_mono (μ := volume) hK_sub
      have hfin : volume (cube (m + 1)) ≠ ⊤ := (Witnesses.cube_symmBody (m + 1)).compact.measure_lt_top.ne
      have h1 : vol K ≤ vol (cube (m + 1)) := ENNReal.toReal_mono hfin this
      rwa [Witnesses.vol_cube] at h1
    -- Base case m = 0 (n = 1)
    by_cases hm0 : m = 0
    · subst hm0
      -- K ⊆ cube 1 is compact, convex, unconditional, nonempty interior -> K = coordStrip 0 (volFrac K)!
      let S0 : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ K}
      have hS0_eq : ∀ x : Space 1, x ∈ K ↔ x 0 ∈ S0 := by
        intro x; simp only [S0, mem_setOf_eq]
        have hx : (fun _ : Fin 1 => x 0) = x := by ext i; fin_cases i; rfl
        rw [hx]
      have hS0_bdd : BddAbove S0 := ⟨1, fun t ht => ((Witnesses.cube_eq_pi 1 ▸ hK_sub ht) 0 (mem_univ 0)).2⟩
      have h0_mem_S0 : (0 : ℝ) ∈ S0 := by
        show (fun _ : Fin 1 => (0 : ℝ)) ∈ K
        exact interior_subset (zero_mem_interior_of_unconditional hK hU)
      have hS0_ne : S0.Nonempty := ⟨0, h0_mem_S0⟩
      let r : ℝ := sSup S0
      have hr0 : 0 ≤ r := le_csSup hS0_bdd h0_mem_S0
      have hr1 : r ≤ 1 := csSup_le hS0_ne fun t ht => ((Witnesses.cube_eq_pi 1 ▸ hK_sub ht) 0 (mem_univ 0)).2
      have hS0_closed : IsClosed S0 :=
        hK.compact.isClosed.preimage (continuous_pi fun _ => continuous_id)
      have hr_mem : r ∈ S0 := hS0_closed.csSup_mem hS0_ne hS0_bdd
      have hneg_mem : -r ∈ S0 := by
        have h1 := hU 0 (fun _ => r) hr_mem
        change (fun _ : Fin 1 => -r) ∈ K
        convert h1 using 1; ext i; fin_cases i; simp [coordReflect]
      have hS0_Icc : S0 = Icc (-r) r := by
        apply Subset.antisymm
        · intro t ht
          have hnt : -t ∈ S0 := by
            have h1 := hU 0 (fun _ => t) ht
            change (fun _ : Fin 1 => -t) ∈ K
            convert h1 using 1; ext i; fin_cases i; simp [coordReflect]
          exact ⟨by linarith [le_csSup hS0_bdd hnt], le_csSup hS0_bdd ht⟩
        · intro t ht
          by_cases hr_zero : r = 0
          · have ht0 : t = 0 := by rw [hr_zero] at ht; linarith [ht.1, ht.2]
            rw [ht0, ← hr_zero]; exact hr_mem
          · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
            set θ := (t + r) / (2 * r)
            have hθ0 : 0 ≤ θ := div_nonneg (by linarith [ht.1]) (by linarith)
            have hθ1 : 0 ≤ 1 - θ := by
              have : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [ht.2])
              linarith
            have ht_eq : (fun _ : Fin 1 => t) = (1 - θ) • (fun _ : Fin 1 => -r) + θ • (fun _ : Fin 1 => r) := by
              ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ]
              field_simp [hr_pos.ne']; ring
            change (fun _ : Fin 1 => t) ∈ K
            rw [ht_eq]
            exact hK.convex hneg_mem hr_mem hθ1 hθ0 (by ring)
      have hK_strip : K = coordStrip 0 r := by
        ext x
        rw [hS0_eq x, hS0_Icc]
        simp only [coordStrip, mem_ofPred_eq, mem_Icc, abs_le, Witnesses.cube_eq_pi, mem_univ_pi]
        constructor
        · intro hx; exact ⟨fun i => by
            have hi0 : i = 0 := Fin.ext (by omega)
            rw [hi0]; exact ⟨by linarith [hx.1, hr1], by linarith [hx.2, hr1]⟩, hx⟩
        · intro hx; exact hx.2
      have hr_pos : 0 < r := by
        by_contra h; push Not at h
        have hr_eq0 : r = 0 := le_antisymm h hr0
        rw [hK_strip, hr_eq0] at hp_pos
        have hvol0 : vol (coordStrip (0 : Fin 1) 0) = 0 := by
          have hsub0 : coordStrip (0 : Fin 1) 0 ⊆ {(0 : Space 1)} := by
            intro x hx; ext i; fin_cases i
            have : |x 0| ≤ 0 := hx.2
            exact abs_nonpos_iff.mp this
          unfold vol
          rw [Measure.real, measure_mono_null hsub0 (Set.Finite.measure_zero (by simp) volume)]
          simp
        rw [volFrac, hvol0, zero_div] at hp_pos
        exact lt_irrefl 0 hp_pos
      have hst := coordStrip_stats (by omega : 1 ≤ 1) (0 : Fin 1) hr_pos hr1
      have hp_eq : volFrac K = r := by rw [hK_strip, hst.1]
      rw [hp_eq, hK_strip]
      exact ⟨hst.2.1.le, ⟨fun _ => ⟨0, rfl⟩, fun _ => hst.2.1⟩⟩
    -- Inductive step: m ≥ 1!
    have hm1 : 1 ≤ m := by omega
    let ih_m := ih hm1
    -- Split off coordinate 0 : Fin (m + 1)
    let e : Space (m + 1) ≃ᵐ ℝ × Space m := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    -- Slice K_t = {y : Space m | Fin.cons t y ∈ K}
    let Kslice : ℝ → Set (Space m) := fun t => {y : Space m | Fin.cons t y ∈ K}
    have hcons_cont : ∀ t : ℝ, Continuous (fun y : Space m => (Fin.cons t y : Space (m + 1))) := fun t =>
      continuous_pi fun k => by
        refine Fin.cases ?_ (fun j => ?_) k
        · simpa using (continuous_const : Continuous fun _ : Space m => t)
        · simpa using (continuous_apply j : Continuous fun y : Space m => y j)
    have he_symm : ∀ (t : ℝ) (y : Space m), e.symm (t, y) = Fin.cons t y := by
      intro t y; ext k
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [Fin.insertNth]
      · simp [Fin.insertNth]
    have hslice_sub : ∀ t, Kslice t ⊆ cube m := by
      intro t y hy
      rw [Witnesses.cube_eq_pi]; intro j _
      have h1 := (Witnesses.cube_eq_pi (m + 1) ▸ hK_sub hy) j.succ (mem_univ _)
      simpa using h1
    have hslice_closed : ∀ t, IsClosed (Kslice t) := fun t =>
      hK.compact.isClosed.preimage (hcons_cont t)
    have hslice_compact : ∀ t, IsCompact (Kslice t) := fun t =>
      IsCompact.of_isClosed_subset (Witnesses.cube_symmBody m).compact (hslice_closed t) (hslice_sub t)
    have hslice_convex : ∀ t, Convex ℝ (Kslice t) := by
      intro t x hx y hy a b ha hb hab
      change Fin.cons t (a • x + b • y) ∈ K
      have hlin : Fin.cons t (a • x + b • y) = a • Fin.cons t x + b • Fin.cons t y := by
        ext k; refine Fin.cases ?_ (fun j => ?_) k
        · simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -t * hab
        · simp
      rw [hlin]
      exact hK.convex hx hy ha hb hab
    have hslice_uncond : ∀ t, Unconditional (Kslice t) := by
      intro t j y hy
      change Fin.cons t (coordReflect j y) ∈ K
      have h1 := hU j.succ (Fin.cons t y) hy
      convert h1 using 1
      ext k; refine Fin.cases ?_ (fun i => ?_) k
      · simp [coordReflect, (Fin.succ_ne_zero j).symm]
      · by_cases hij : i = j
        · subst hij; simp [coordReflect]
        · simp [coordReflect, hij]
    have hslice_even : ∀ t, Kslice (-t) = Kslice t := by
      intro t; ext y
      have h1 : ∀ s, y ∈ Kslice s → y ∈ Kslice (-s) := fun s hy => by
        have h := hU 0 (Fin.cons s y) hy
        change Fin.cons (-s) y ∈ K
        convert h using 1
        ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp [coordReflect]
      exact ⟨fun hy => by simpa using h1 (-t) hy, h1 t⟩
    have hslice_nested : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → Kslice t₂ ⊆ Kslice t₁ := by
      intro t₁ t₂ ht₁ ht₁₂ y hy
      rcases eq_or_lt_of_le (le_trans ht₁ ht₁₂) with h0 | ht₂_pos
      · have : t₁ = t₂ := by linarith
        rwa [this]
      · have hy_neg : Fin.cons (-t₂) y ∈ K := by
          rw [← hslice_even t₂] at hy; exact hy
        set θ := (t₁ + t₂) / (2 * t₂) with hθ_def
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : 0 ≤ 1 - θ := by
          have : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        have hcomb : Fin.cons t₁ y = (1 - θ) • Fin.cons (-t₂) y + θ • Fin.cons t₂ y := by
          ext k; refine Fin.cases ?_ (fun j => ?_) k
          · simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθ_def]
            field_simp [ht₂_pos.ne']; ring
          · simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        change Fin.cons t₁ y ∈ K
        rw [hcomb]
        exact hK.convex hy_neg hy hθ1 hθ0 (by ring)
    -- Slice volume fraction f(t) = volFrac (Kslice t)
    let f : ℝ → ℝ := fun t => volFrac (Kslice t)
    have hf_even : ∀ t, f (-t) = f t := fun t => by dsimp only [f]; rw [hslice_even]
    have hf0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t := fun t _ =>
      div_nonneg ENNReal.toReal_nonneg (by positivity)
    have hf1 : ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ 1 := by
      intro t _
      dsimp only [f]
      rw [volFrac, div_le_one (by positivity)]
      have h1 : vol (Kslice t) ≤ vol (cube m) :=
        ENNReal.toReal_mono (Witnesses.cube_symmBody m).compact.measure_lt_top.ne
          (measure_mono (hslice_sub t))
      rwa [Witnesses.vol_cube] at h1
    have hf_anti : AntitoneOn f (Icc (0 : ℝ) 1) := by
      intro t₁ ht₁ t₂ ht₂ h₁₂
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact ENNReal.toReal_mono (hslice_compact t₁).measure_lt_top.ne
        (measure_mono (hslice_nested ht₁.1 h₁₂))
    -- Log-concavity of f via Prékopa–Leindler (`PDE.PrekopaLeindlerProof.ennreal_vec`)!
    have hf_lc : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, 0 < θ → θ < 1 →
        f t₁ ^ (1 - θ) * f t₂ ^ θ ≤ f ((1 - θ) * t₁ + θ * t₂) := by
      intro t₁ _ t₂ _ θ hθ0 hθ1
      have h1θ : 0 < 1 - θ := by linarith
      set t := (1 - θ) * t₁ + θ * t₂ with ht_def
      have hPL := PDE.PrekopaLeindlerProof.ennreal_vec m h1θ (by linarith : 1 - θ < 1)
        (f := (Kslice t₁).indicator 1) (g := (Kslice t₂).indicator 1) (k := (Kslice t).indicator 1)
        (measurable_one.indicator (hslice_closed t₁).measurableSet)
        (measurable_one.indicator (hslice_closed t₂).measurableSet)
        (measurable_one.indicator (hslice_closed t).measurableSet)
        (fun x y => by
          by_cases hx : x ∈ Kslice t₁
          · by_cases hy : y ∈ Kslice t₂
            · have hmem : (1 - θ) • x + (1 - (1 - θ)) • y ∈ Kslice t := by
                have h11 : 1 - (1 - θ) = θ := by ring
                rw [h11]
                change Fin.cons t ((1 - θ) • x + θ • y) ∈ K
                have hlin : Fin.cons t ((1 - θ) • x + θ • y) =
                    (1 - θ) • Fin.cons t₁ x + θ • Fin.cons t₂ y := by
                  ext k; refine Fin.cases ?_ (fun j => ?_) k
                  · simp [ht_def]
                  · simp
                rw [hlin]
                exact hK.convex hx hy h1θ.le hθ0.le (by ring)
              have hmem' : (1 - θ) • x + θ • y ∈ Kslice t := by
                rwa [show 1 - (1 - θ) = θ by ring] at hmem
              simp [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hmem', ENNReal.one_rpow]
            · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (by linarith : 0 < 1 - (1 - θ)), mul_zero]
              exact bot_le
          · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos h1θ, zero_mul]
            exact bot_le)
      rw [lintegral_indicator_one (hslice_closed t₁).measurableSet,
        lintegral_indicator_one (hslice_closed t₂).measurableSet,
        lintegral_indicator_one (hslice_closed t).measurableSet,
        show 1 - (1 - θ) = θ by ring] at hPL
      have hvol_le : vol (Kslice t₁) ^ (1 - θ) * vol (Kslice t₂) ^ θ ≤ vol (Kslice t) := by
        have hto := ENNReal.toReal_mono (hslice_compact t).measure_lt_top.ne hPL
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto
        exact hto
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hvol_nn : ∀ s : Set (Space m), 0 ≤ vol s := fun _ => ENNReal.toReal_nonneg
      dsimp only [f, volFrac]
      rw [Real.div_rpow (hvol_nn _) h2pos.le, Real.div_rpow (hvol_nn _) h2pos.le,
        div_mul_div_comm, ← Real.rpow_add h2pos, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
      exact div_le_div_of_nonneg_right hvol_le h2pos.le
    -- Nonempty interior of Kslice t whenever t ∈ [0, b) where b = sSup {t ∈ [0, 1] : (Kslice t).Nonempty}
    have h0_int : (0 : Space (m + 1)) ∈ interior K := zero_mem_interior_of_unconditional hK hU
    obtain ⟨δ0, hδ0_pos, hball0⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0_int)
    have hKslice0_ball : Metric.ball (0 : Space m) δ0 ⊆ Kslice 0 := by
      intro y hy
      have hdist : dist (Fin.cons (0 : ℝ) y : Space (m + 1)) 0 < δ0 := by
        rw [dist_zero_right, pi_norm_lt_iff hδ0_pos]
        intro k; refine Fin.cases ?_ (fun j => ?_) k
        · simpa using hδ0_pos
        · have hy' := (pi_norm_lt_iff hδ0_pos).mp (by simpa [Metric.mem_ball, dist_zero_right] using hy) j
          simpa using hy'
      change Fin.cons (0 : ℝ) y ∈ K
      exact interior_subset (hball0 hdist)
    have hslice_body_of_gt : ∀ {t t' : ℝ}, 0 ≤ t → t < t' → (Kslice t').Nonempty →
        ConvexBody (Kslice t) := by
      intro t t' ht htt' ⟨y', hy'⟩
      refine ⟨hslice_compact t, hslice_convex t, ?_⟩
      have ht'_pos : 0 < t' := by linarith
      set lam := t / t' with hlam_def
      have hlam0 : 0 ≤ lam := div_nonneg ht ht'_pos.le
      have hlam1 : lam < 1 := (div_lt_one ht'_pos).mpr htt'
      have h1lam : 0 < 1 - lam := by linarith
      refine ⟨lam • y', ?_⟩
      have hopen : IsOpen (Metric.ball (lam • y') ((1 - lam) * δ0)) := Metric.isOpen_ball
      have hsub : Metric.ball (lam • y') ((1 - lam) * δ0) ⊆ Kslice t := by
        intro z hz
        let u : Space m := (1 - lam)⁻¹ • (z - lam • y')
        have hu_ball : u ∈ Metric.ball (0 : Space m) δ0 := by
          rw [Metric.mem_ball, dist_zero_right]
          rw [Metric.mem_ball, dist_eq_norm] at hz
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1lam]
          exact (inv_mul_lt_iff₀ h1lam).mpr hz
        have hu0 : Fin.cons 0 u ∈ K := hKslice0_ball hu_ball
        have hz_eq : Fin.cons t z = (1 - lam) • Fin.cons 0 u + lam • Fin.cons t' y' := by
          ext k; refine Fin.cases ?_ (fun j => ?_) k
          · simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, hlam_def]
            field_simp [ht'_pos.ne']
          · simp only [Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, Pi.sub_apply]
            field_simp [h1lam.ne']; ring
        change Fin.cons t z ∈ K
        rw [hz_eq]
        exact hK.convex hu0 hy' h1lam.le hlam0 (by ring)
      exact interior_maximal hsub hopen (Metric.mem_ball_self (mul_pos h1lam hδ0_pos))
    -- Define b = sSup {t ∈ Icc 0 1 | (Kslice t).Nonempty}
    let Tne : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (Kslice t).Nonempty}
    have hTne_nonempty : Tne.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨0, show (Fin.cons (0 : ℝ) (0 : Space m) : Space (m + 1)) ∈ K by
      convert interior_subset h0_int using 1; ext k; refine Fin.cases rfl (fun _ => rfl) k⟩⟩
    have hTne_bdd : BddAbove Tne := ⟨1, fun _ ht => ht.1.2⟩
    let b : ℝ := sSup Tne
    have hb1 : b ≤ 1 := csSup_le hTne_nonempty fun _ ht => ht.1.2
    have hb0 : 0 < b := by
      -- Since B(0, δ0) ⊆ K, min (δ0/2) 1 ∈ Tne!
      set t0 := min (δ0 / 2) 1 with ht0_def
      have ht0_pos : 0 < t0 := lt_min (half_pos hδ0_pos) zero_lt_one
      have ht0_mem : t0 ∈ Tne := by
        refine ⟨⟨ht0_pos.le, min_le_right _ _⟩, ⟨0, ?_⟩⟩
        change Fin.cons t0 (0 : Space m) ∈ K
        have hdist : dist (Fin.cons t0 (0 : Space m) : Space (m + 1)) 0 < δ0 := by
          rw [dist_zero_right, pi_norm_lt_iff hδ0_pos]
          intro k; refine Fin.cases ?_ (fun j => ?_) k
          · simp only [Fin.cons_zero, Real.norm_eq_abs, abs_of_pos ht0_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0_pos)
          · simpa using hδ0_pos
        exact interior_subset (hball0 hdist)
      exact lt_of_lt_of_le ht0_pos (le_csSup hTne_bdd ht0_mem)
    have hslice_body : ∀ t ∈ Ico (0 : ℝ) b, ConvexBody (Kslice t) := by
      intro t ht
      obtain ⟨t', ht'T, htt'⟩ := exists_lt_of_lt_csSup hTne_nonempty ht.2
      exact hslice_body_of_gt ht.1 htt' ht'T.2
    have hslice_empty : ∀ t ∈ Icc (0 : ℝ) 1, b < t → Kslice t = ∅ := by
      intro t ht hbt
      by_contra hne
      rw [← ne_eq, ← Set.nonempty_iff_ne_empty] at hne
      exact not_le_of_gt hbt (le_csSup hTne_bdd ⟨ht, hne⟩)
    -- Fubini formulas for volFrac K and 3 * volFrac K * meanSqRadius K
    let E : Set (ℝ × Space m) := e '' K
    have hE_eq : E = {q : ℝ × Space m | Fin.cons q.1 q.2 ∈ K} := by
      ext ⟨t, y⟩
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hx' : x = Fin.cons t y := by
          have := congrArg e.symm hxy
          rw [e.symm_apply_apply, he_symm] at this
          exact this
        change Fin.cons t y ∈ K
        rwa [← hx']
      · intro h
        exact ⟨Fin.cons t y, h, by rw [← he_symm, e.apply_symm_apply]⟩
    have hcont_cons : Continuous (fun q : ℝ × Space m => (Fin.cons q.1 q.2 : Space (m + 1))) :=
      continuous_pi fun k => by
        refine Fin.cases ?_ (fun j => ?_) k
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd
    have hEm : MeasurableSet E := by
      rw [hE_eq]
      exact (hK.compact.isClosed.preimage hcont_cons).measurableSet
    have hE_compact : IsCompact E := by
      have hE_sub : E ⊆ Icc (-1 : ℝ) 1 ×ˢ cube m := by
        rintro ⟨t, y⟩ hq
        rw [hE_eq] at hq
        have hqQ := Witnesses.cube_eq_pi (m + 1) ▸ hK_sub hq
        exact ⟨by simpa using hqQ 0 (mem_univ 0), by rw [Witnesses.cube_eq_pi]; intro j _; simpa using hqQ j.succ (mem_univ _)⟩
      exact IsCompact.of_isClosed_subset (isCompact_Icc.prod (Witnesses.cube_symmBody m).compact)
        (by rw [hE_eq]; exact hK.compact.isClosed.preimage hcont_cons) hE_sub
    have hK_pre : K = e ⁻¹' E := by ext x; simp [E]
    have hfubini : ∀ (F : ℝ × Space m → ℝ), Continuous F →
        (∀ t y, F (-t, y) = F (t, y)) →
        (∫ x in K, F (e x)) = 2 * ∫ t in Icc (0 : ℝ) 1, ∫ y in Kslice t, F (t, y) := by
      intro F hF hFeven
      rw [← integral_indicator hK.compact.isClosed.measurableSet]
      have hrew : K.indicator (fun x => F (e x)) = fun x => E.indicator F (e x) := by
        ext x
        have hx : x ∈ K ↔ e x ∈ E := by rw [hK_pre]; rfl
        by_cases hm : x ∈ K
        · rw [indicator_of_mem hm, indicator_of_mem (hx.mp hm)]
        · rw [indicator_of_notMem hm, indicator_of_notMem (mt hx.mpr hm)]
      rw [hrew, hmp.integral_comp e.measurableEmbedding (E.indicator F), Measure.volume_eq_prod]
      have hintE : Integrable (E.indicator F) (volume.prod volume) := by
        rw [integrable_indicator_iff hEm]
        exact hF.continuousOn.integrableOn_compact hE_compact
      rw [integral_prod _ hintE]
      have hinner : ∀ t : ℝ, (∫ y : Space m, E.indicator F (t, y)) =
          (Icc (-1 : ℝ) 1).indicator (fun s => ∫ y in Kslice s, F (s, y)) t := by
        intro t
        by_cases ht : t ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem ht]
          have hslice_eq : (fun y : Space m => E.indicator F (t, y)) = (Kslice t).indicator (fun y => F (t, y)) := by
            ext y; simp only [E, hE_eq, Kslice, mem_setOf_eq]
            by_cases hy : Fin.cons t y ∈ K <;> simp [hy]
          rw [hslice_eq, integral_indicator (hslice_closed t).measurableSet]
        · rw [indicator_of_notMem ht]
          have hzero : (fun y : Space m => E.indicator F (t, y)) = 0 := by
            ext y
            have hnot : (t, y) ∉ E := by
              intro hm; rw [hE_eq] at hm
              have := (Witnesses.cube_eq_pi (m + 1) ▸ hK_sub hm) 0 (mem_univ 0)
              exact ht (by simpa using this)
            simp [hnot]
          simp [hzero]
      simp_rw [hinner]
      rw [integral_indicator measurableSet_Icc]
      -- Split [-1, 1] into [-1, 0] and [0, 1] and use evenness!
      let G : ℝ → ℝ := fun s => ∫ y in Kslice s, F (s, y)
      have hGeven : ∀ s, G (-s) = G s := fun s => by
        dsimp only [G]; rw [hslice_even]
        refine setIntegral_congr_fun (hslice_closed s).measurableSet fun y _ => hFeven s y
      have hGint : IntegrableOn G (Icc (-1 : ℝ) 1) volume := by
        have h1 := hintE.integral_prod_left
        have heq : (fun t => ∫ y, E.indicator F (t, y)) = (Icc (-1 : ℝ) 1).indicator G := funext hinner
        rw [heq, integrable_indicator_iff measurableSet_Icc] at h1
        exact h1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hi1 : IntervalIntegrable G volume (-1) 0 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
          (hGint.mono_set (Icc_subset_Icc_right (by norm_num)))
      have hi2 : IntervalIntegrable G volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (hGint.mono_set (Icc_subset_Icc_left (by norm_num)))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hneg : (∫ t in (-1 : ℝ)..0, G t) = ∫ t in (0 : ℝ)..1, G t := by
        have hc := intervalIntegral.integral_comp_neg G (a := (-1 : ℝ)) (b := 0)
        simp only [neg_zero, neg_neg] at hc
        have hcon : (∫ t in (-1 : ℝ)..0, G (-t)) = ∫ t in (-1 : ℝ)..0, G t :=
          intervalIntegral.integral_congr fun t _ => hGeven t
        rw [← hcon, hc]
      rw [hneg, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      ring
    -- 1. volFrac K = ∫ t in Icc 0 1, f t
    have hvolFrac_eq : volFrac K = ∫ t in Icc (0 : ℝ) 1, f t := by
      have h1 := hfubini (fun _ => (1 : ℝ)) continuous_const (fun _ _ => rfl)
      simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
      change vol K = 2 * ∫ t in Icc (0 : ℝ) 1, vol (Kslice t) at h1
      rw [volFrac, h1, pow_succ]
      have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hdiv : (2 * ∫ t in Icc (0 : ℝ) 1, vol (Kslice t)) / ((2 : ℝ) ^ m * 2) =
          ((2 : ℝ) ^ m)⁻¹ * ∫ t in Icc (0 : ℝ) 1, vol (Kslice t) := by
        field_simp [h2ne]
      rw [hdiv, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      simp [f, volFrac, div_eq_mul_inv, mul_comm]
    -- 2. 3 * volFrac K * meanSqRadius K = ∫ t in Icc 0 1, (3 * t^2 * f t + 3 * (∫ y in Kslice t, sqNorm y) / 2^m)
    let q : ℝ → ℝ := fun t => 3 * (∫ y in Kslice t, sqNorm y) / (2 : ℝ) ^ m
    have hsq_eq : 3 * volFrac K * meanSqRadius K = ∫ t in Icc (0 : ℝ) 1, (3 * t ^ 2 * f t + q t) := by
      have hmean : meanSqRadius K = (∫ x in K, sqNorm x) / vol K := by
        rw [meanSqRadius]
        have hfun : (fun x => sqNorm x * unif K x) = K.indicator (fun x => sqNorm x * (vol K)⁻¹) := by
          ext x; by_cases hx : x ∈ K <;> simp [unif, hx]
        rw [hfun, integral_indicator hK.compact.isClosed.measurableSet, integral_mul_const, div_eq_mul_inv]
      have hsq_split : (∫ x in K, sqNorm x) = ∫ x in K, ((e x).1 ^ 2 + sqNorm (e x).2) := by
        refine setIntegral_congr_fun hK.compact.isClosed.measurableSet fun x _ => ?_
        simp only [sqNorm, e, MeasurableEquiv.piFinSuccAbove_apply]
        exact Fin.sum_univ_succ (fun k => (x k) ^ 2)
      have hFub := hfubini (fun p : ℝ × Space m => p.1 ^ 2 + sqNorm p.2)
        (by unfold sqNorm; fun_prop) (fun t y => by ring)
      rw [hmean, volFrac, hsq_split, hFub]
      have hvne : vol K ≠ 0 := hK.vol_pos.ne'
      have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      have halg : 3 * (vol K / (2 : ℝ) ^ (m + 1)) * ((2 * ∫ t in Icc (0 : ℝ) 1,
            ∫ y in Kslice t, (t ^ 2 + sqNorm y)) / vol K) =
          (3 / (2 : ℝ) ^ m) * ∫ t in Icc (0 : ℝ) 1, ∫ y in Kslice t, (t ^ 2 + sqNorm y) := by
        rw [pow_succ]; field_simp [hvne, h2ne]
      rw [halg, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      have hadd : (∫ y in Kslice t, (t ^ 2 + sqNorm y)) =
          t ^ 2 * vol (Kslice t) + ∫ y in Kslice t, sqNorm y := by
        rw [integral_add (continuousOn_const.integrableOn_compact (hslice_compact t))
          ((by unfold sqNorm; fun_prop : Continuous (sqNorm (n := m))).continuousOn.integrableOn_compact (hslice_compact t)),
          setIntegral_const, smul_eq_mul, mul_comm]
        rfl
      rw [hadd]
      simp only [f, q, volFrac]; ring
    -- 3. Pointwise inductive bound on q(t) ≤ (m - 1) * f(t) + f(t)^3 for all t ∈ [0, 1] \ {b}
    have hq_le : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ b → q t ≤ ((m : ℝ) - 1) * f t + f t ^ 3 := by
      intro t ht htb
      by_cases hlt : t < b
      · have hbody : ConvexBody (Kslice t) := hslice_body t ⟨ht.1, hlt⟩
        have hih := (ih_m (Kslice t) hbody (hslice_sub t) (hslice_uncond t)).1
        have hmean_t : meanSqRadius (Kslice t) = (∫ y in Kslice t, sqNorm y) / vol (Kslice t) := by
          rw [meanSqRadius]
          have hfun : (fun y => sqNorm y * unif (Kslice t) y) =
              (Kslice t).indicator (fun y => sqNorm y * (vol (Kslice t))⁻¹) := by
            ext y; by_cases hy : y ∈ Kslice t <;> simp [unif, hy]
          rw [hfun, integral_indicator (hslice_closed t).measurableSet, integral_mul_const, div_eq_mul_inv]
        have hft_pos : 0 < f t := div_pos hbody.vol_pos (by positivity)
        have hq_eq : q t = f t * (3 * meanSqRadius (Kslice t)) := by
          rw [hmean_t]; simp only [q, f, volFrac]
          have hvne : vol (Kslice t) ≠ 0 := hbody.vol_pos.ne'
          field_simp [hvne]
        rw [hq_eq]
        have := mul_le_mul_of_nonneg_left hih hft_pos.le
        linarith
      · have hgt : b < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm htb)
        have hemp : Kslice t = ∅ := hslice_empty t ht hgt
        simp [q, f, volFrac, vol, hemp]
    -- Integrability of q on Icc 0 1 (bounded measurable!)
    have hq_int : IntegrableOn q (Icc (0 : ℝ) 1) volume := by
      -- From hsq_eq and Fubini, t ↦ ∫ y in Kslice t, (t^2 + sqNorm y) is integrable on Icc 0 1!
      have hintE : Integrable (E.indicator fun p : ℝ × Space m => sqNorm p.2) (volume.prod volume) := by
        rw [integrable_indicator_iff hEm]
        exact (by unfold sqNorm; fun_prop : Continuous fun p : ℝ × Space m => sqNorm p.2).continuousOn.integrableOn_compact
          hE_compact
      have h1 := hintE.integral_prod_left
      have heq : (fun t => ∫ y, E.indicator (fun p : ℝ × Space m => sqNorm p.2) (t, y)) =
          (Icc (-1 : ℝ) 1).indicator (fun t => ∫ y in Kslice t, sqNorm y) := by
        ext t
        by_cases ht : t ∈ Icc (-1 : ℝ) 1
        · rw [indicator_of_mem ht]
          have hfun : (fun y : Space m => E.indicator (fun p : ℝ × Space m => sqNorm p.2) (t, y)) =
              (Kslice t).indicator sqNorm := by
            ext y; simp only [E, hE_eq, Kslice, mem_ofPred_eq]
            by_cases hy : Fin.cons t y ∈ K <;> simp [hy]
          rw [hfun, integral_indicator (hslice_closed t).measurableSet]
        · rw [indicator_of_notMem ht]
          have hzero : (fun y : Space m => E.indicator (fun p : ℝ × Space m => sqNorm p.2) (t, y)) = 0 := by
            ext y; have hnot : (t, y) ∉ E := by
              intro hm; rw [hE_eq] at hm; exact ht (by simpa using (Witnesses.cube_eq_pi (m + 1) ▸ hK_sub hm) 0 (mem_univ 0))
            simp [hnot]
          simp [hzero]
      rw [heq, integrable_indicator_iff measurableSet_Icc] at h1
      have h2 := h1.mono_set (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0))
      have hq_def : q = fun t => (3 / (2 : ℝ) ^ m) * ∫ y in Kslice t, sqNorm y := by
        ext t; dsimp only [q]; ring
      rw [hq_def]
      exact h2.const_mul (3 / (2 : ℝ) ^ m)
    -- Integrability of f, f^3, 3*t^2*f via AntitoneOn
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) := by
      have hord : ∀ c : ℝ, MeasurableSet (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic c) := fun c =>
        (⟨fun x hx y hy z hz => ⟨⟨le_trans hx.1.1 hz.1, le_trans hz.2 hy.1.2⟩,
          le_trans (hf_anti hx.1 ⟨le_trans hx.1.1 hz.1, le_trans hz.2 hy.1.2⟩ hz.1) hx.2⟩⟩ :
          OrdConnected (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic c)).measurableSet
      have hm : Measurable ((Icc (0 : ℝ) 1).indicator f) := by
        refine measurable_of_Iic fun c => ?_
        have hpre : ((Icc (0 : ℝ) 1).indicator f) ⁻¹' Iic c =
            (Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic c) ∪ (if (0 : ℝ) ≤ c then (Icc (0 : ℝ) 1)ᶜ else ∅) := by
          ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1
          · simp [hx]
          · by_cases hc : (0 : ℝ) ≤ c <;> simp [hx, hc]
        rw [hpre]
        refine (hord c).union ?_
        split_ifs
        · exact measurableSet_Icc.compl
        · exact MeasurableSet.empty
      exact hm.aestronglyMeasurable.congr (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; simp [ht])
    have hf_int : IntegrableOn f (Icc (0 : ℝ) 1) volume :=
      Integrable.of_bound hf_meas 1 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t ht)]; exact hf1 t ht)
    have hf3_int : IntegrableOn (fun t => f t ^ 3) (Icc (0 : ℝ) 1) volume :=
      Integrable.of_bound (hf_meas.pow 3) 1 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hf0 t ht) 3)]
        exact pow_le_one₀ (hf0 t ht) (hf1 t ht))
    have ht2f_int : IntegrableOn (fun t => 3 * t ^ 2 * f t) (Icc (0 : ℝ) 1) volume :=
      Integrable.of_bound (((by fun_prop : Continuous fun t : ℝ => 3 * t ^ 2).aestronglyMeasurable).mul hf_meas) 3 (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hf0 t ht))]
        have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [hf0 t ht, hf1 t ht])
    -- Integrate hq_le and apply Strip1D.strip_1d_ineq!
    have hq_ae_le : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), q t ≤ ((m : ℝ) - 1) * f t + f t ^ 3 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hneb : ∀ᵐ t ∂volume, t ≠ b := by
        rw [ae_iff]; simpa using (Set.Finite.measure_zero (by simp : ({b} : Set ℝ).Finite) volume)
      filter_upwards [hneb] with t htb ht
      exact hq_le t ht htb
    have h1d := Strip1D.strip_1d_ineq f hf0 hf1 hf_anti hf_lc
    have h1d_ineq : (∫ t in Icc (0 : ℝ) 1, (f t ^ 3 + 3 * t ^ 2 * f t)) ≤
        volFrac K + (volFrac K) ^ 3 := by
      simpa [hvolFrac_eq] using h1d.1
    have hint_q_le : (∫ t in Icc (0 : ℝ) 1, q t) ≤
        ((m : ℝ) - 1) * volFrac K + ∫ t in Icc (0 : ℝ) 1, f t ^ 3 := by
      have hsum_int : IntegrableOn (fun t => ((m : ℝ) - 1) * f t + f t ^ 3) (Icc (0 : ℝ) 1) volume :=
        (hf_int.const_mul ((m : ℝ) - 1)).add hf3_int
      have hmono := integral_mono_ae hq_int hsum_int hq_ae_le
      rw [integral_add (hf_int.const_mul ((m : ℝ) - 1)) hf3_int, integral_const_mul, ← hvolFrac_eq] at hmono
      exact hmono
    have htotal_le : 3 * volFrac K * meanSqRadius K ≤ (m : ℝ) * volFrac K + (volFrac K) ^ 3 := by
      rw [hsq_eq, integral_add ht2f_int hq_int]
      have hadd := integral_add hf3_int ht2f_int
      linarith
    have hmain_le : 3 * meanSqRadius K ≤ ((m + 1 : ℕ) : ℝ) - 1 + (volFrac K) ^ 2 := by
      push_cast; nlinarith
    refine ⟨hmain_le, ⟨fun heq => ?_, ?_⟩⟩
    · -- Equality characterization (→)
      have htotal_eq : 3 * volFrac K * meanSqRadius K = (m : ℝ) * volFrac K + (volFrac K) ^ 3 := by
        push_cast at heq; nlinarith
      have h1d_eq : (∫ t in Icc (0 : ℝ) 1, (f t ^ 3 + 3 * t ^ 2 * f t)) =
          volFrac K + (volFrac K) ^ 3 := by
        rw [hsq_eq, integral_add ht2f_int hq_int] at htotal_eq
        have hadd := integral_add hf3_int ht2f_int
        linarith
      have hq_int_eq : (∫ t in Icc (0 : ℝ) 1, q t) =
          ((m : ℝ) - 1) * volFrac K + ∫ t in Icc (0 : ℝ) 1, f t ^ 3 := by
        rw [hsq_eq, integral_add ht2f_int hq_int] at htotal_eq
        have hadd := integral_add hf3_int ht2f_int
        linarith
      -- Therefore q t = (m - 1) * f t + f t ^ 3 a.e. on Icc 0 1!
      have hq_ae_eq : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), q t = ((m : ℝ) - 1) * f t + f t ^ 3 := by
        have hdiff_int : IntegrableOn (fun t => ((m : ℝ) - 1) * f t + f t ^ 3 - q t) (Icc (0 : ℝ) 1) volume :=
          ((hf_int.const_mul ((m : ℝ) - 1)).add hf3_int).sub hq_int
        have hdiff_nn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun t => ((m : ℝ) - 1) * f t + f t ^ 3 - q t) :=
          hq_ae_le.mono fun t ht => sub_nonneg.mpr ht
        have hdiff_zero : (∫ t in Icc (0 : ℝ) 1, (((m : ℝ) - 1) * f t + f t ^ 3 - q t)) = 0 := by
          have h1 : IntegrableOn (fun t => ((m : ℝ) - 1) * f t + f t ^ 3) (Icc (0 : ℝ) 1) volume :=
            (hf_int.const_mul ((m : ℝ) - 1)).add hf3_int
          rw [integral_sub h1 hq_int, integral_add (hf_int.const_mul ((m : ℝ) - 1)) hf3_int,
            integral_const_mul, ← hvolFrac_eq, hq_int_eq, sub_self]
        exact ((integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero).mono fun t ht => by
          simp only [Pi.zero_apply] at ht; linarith
      -- Apply equality case of Strip1D!
      have h1d_cases := (h1d.2).mp (by simpa [hvolFrac_eq] using h1d_eq)
      rw [← hvolFrac_eq] at h1d_cases
      rcases h1d_cases with hconst | hind
      · -- Case A: f =ᵃᵉ p on [0, 1] -> all slices Kslice t (0 ≤ t < 1) coincide with some coordStrip j p!
        -- First show f t = volFrac K for every t ∈ Ioo 0 1 (using antitone + density of a.e. set)
        have hf_const : ∀ t ∈ Ioo (0 : ℝ) 1, f t = volFrac K := by
          intro t ht
          have hdense : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ s ∈ Ioo u v, f s = volFrac K := by
            intro u v hu huv hv
            have hpos : 0 < volume (Ioo u v) := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
            by_contra hall; push Not at hall
            have hsub : Ioo u v ⊆ {s ∈ Icc (0 : ℝ) 1 | f s ≠ volFrac K} :=
              fun s hs => ⟨⟨le_trans hu hs.1.le, le_trans hs.2.le hv⟩, hall s hs⟩
            have hzero : volume {s ∈ Icc (0 : ℝ) 1 | f s ≠ volFrac K} = 0 := by
              rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hconst
              convert hconst using 2; ext s; simp [not_imp, and_assoc]
            exact hpos.ne' (measure_mono_null hsub hzero)
          obtain ⟨s₁, hs₁, hfs₁⟩ := hdense 0 t le_rfl ht.1 ht.2.le
          obtain ⟨s₂, hs₂, hfs₂⟩ := hdense t 1 ht.1.le ht.2 le_rfl
          have hle1 : f t ≤ f s₁ := hf_anti ⟨hs₁.1.le, le_trans hs₁.2.le ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hs₁.2.le
          have hle2 : f s₂ ≤ f t := hf_anti ⟨ht.1.le, ht.2.le⟩ ⟨le_trans ht.1.le hs₂.1.le, hs₂.2.le⟩ hs₂.1.le
          linarith
        -- Thus b = 1 (since f t = p > 0 for all t ∈ (0, 1))
        have hb_eq1 : b = 1 := by
          refine le_antisymm hb1 ?_
          by_contra hlt; push Not at hlt
          set t' := (b + 1) / 2 with ht'_def
          have ht'_Ioo : t' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hft' : f t' = volFrac K := hf_const t' ht'_Ioo
          have hemp : Kslice t' = ∅ := hslice_empty t' ⟨ht'_Ioo.1.le, ht'_Ioo.2.le⟩ (by linarith)
          simp [f, volFrac, vol, Measure.real, hemp] at hft'
          simp only [volFrac, vol, Measure.real] at hp_pos
          linarith
        -- Pick t₀ ∈ (0, 1) where q t₀ = (m - 1) * f t₀ + f t₀ ^ 3!
        have hex_t0 : ∃ t₀ ∈ Ioo (0 : ℝ) 1, q t₀ = ((m : ℝ) - 1) * f t₀ + f t₀ ^ 3 := by
          have hpos : 0 < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
          by_contra hall; push Not at hall
          have hsub : Ioo (0 : ℝ) 1 ⊆ {t ∈ Icc (0 : ℝ) 1 | q t ≠ ((m : ℝ) - 1) * f t + f t ^ 3} :=
            fun t ht => ⟨⟨ht.1.le, ht.2.le⟩, hall t ht⟩
          have hzero : volume {t ∈ Icc (0 : ℝ) 1 | q t ≠ ((m : ℝ) - 1) * f t + f t ^ 3} = 0 := by
            rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hq_ae_eq
            convert hq_ae_eq using 2; ext t; simp [not_imp, and_assoc]
          exact hpos.ne' (measure_mono_null hsub hzero)
        obtain ⟨t₀, ht₀, hqt₀⟩ := hex_t0
        have hbody_t0 : ConvexBody (Kslice t₀) := hslice_body t₀ ⟨ht₀.1.le, by rw [hb_eq1]; exact ht₀.2⟩
        have hft₀ : volFrac (Kslice t₀) = volFrac K := hf_const t₀ ht₀
        have hmean_t0 : 3 * meanSqRadius (Kslice t₀) = (m : ℝ) - 1 + (volFrac (Kslice t₀)) ^ 2 := by
          have hm0 : meanSqRadius (Kslice t₀) = (∫ y in Kslice t₀, sqNorm y) / vol (Kslice t₀) := by
            rw [meanSqRadius]
            have hfun : (fun y => sqNorm y * unif (Kslice t₀) y) =
                (Kslice t₀).indicator (fun y => sqNorm y * (vol (Kslice t₀))⁻¹) := by
              ext y; by_cases hy : y ∈ Kslice t₀ <;> simp [unif, hy]
            rw [hfun, integral_indicator (hslice_closed t₀).measurableSet, integral_mul_const, div_eq_mul_inv]
          have hq_eq : q t₀ = volFrac (Kslice t₀) * (3 * meanSqRadius (Kslice t₀)) := by
            rw [hm0]; simp only [q, volFrac]
            have hvne : vol (Kslice t₀) ≠ 0 := hbody_t0.vol_pos.ne'
            field_simp [hvne]
          change q t₀ = ((m : ℝ) - 1) * volFrac (Kslice t₀) + (volFrac (Kslice t₀)) ^ 3 at hqt₀
          have hp0 : 0 < volFrac (Kslice t₀) := by rw [hft₀]; exact hp_pos
          nlinarith
        obtain ⟨j, hj⟩ := (ih_m (Kslice t₀) hbody_t0 (hslice_sub t₀) (hslice_uncond t₀)).2.mp hmean_t0
        rw [hft₀] at hj
        -- All slices Kslice t for t ∈ (0, 1) equal Kslice t₀ = coordStrip j (volFrac K)!
        have hall_slices : ∀ t ∈ Ioo (0 : ℝ) 1, Kslice t = coordStrip j (volFrac K) := by
          intro t ht
          have hbody_t : ConvexBody (Kslice t) := hslice_body t ⟨ht.1.le, by rw [hb_eq1]; exact ht.2⟩
          have hvol_eq : vol (Kslice t) = vol (Kslice t₀) := by
            have h1 : f t = f t₀ := by rw [hf_const t ht, hf_const t₀ ht₀]
            simp only [f, volFrac] at h1
            have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
            exact (div_left_inj' h2ne).mp h1
          rw [← hj]
          rcases le_total t t₀ with hle | hle
          · exact (eq_of_subset_of_vol_eq hbody_t hbody_t0 (hslice_nested ht.1.le hle) hvol_eq.symm).symm
          · exact eq_of_subset_of_vol_eq hbody_t0 hbody_t (hslice_nested ht₀.1.le hle) hvol_eq
        refine ⟨j.succ, ?_⟩
        ext x
        constructor
        · intro hx
          refine ⟨hK_sub hx, ?_⟩
          -- For any s ∈ (0, 1), Fin.cons (s * |x 0|) (fun i => s * x i.succ)? Simpler:
          -- if |x 0| < 1, |x 0| ∈ [0, 1), pick t = max (|x 0|) (1/2) or use nestedness!
          -- Better: x_rest = fun i => x i.succ ∈ Kslice |x 0|!
          -- For any k : ℕ, (1 - 1/(k+2)) • x ∈ K (since 0 ∈ K) and has |first coord| < 1!
          have hx_rest : ∀ ε : ℝ, 0 < ε → ε < 1 → |(1 - ε) * x j.succ| ≤ volFrac K := by
            intro ε hε0 hε1
            have hmem : (1 - ε) • x ∈ K := by
              have h0K : (0 : Space (m + 1)) ∈ K := interior_subset h0_int
              simpa using hK.convex hx h0K (by linarith : 0 ≤ 1 - ε) hε0.le (by ring)
            have hx0_abs : |(1 - ε) * x 0| < 1 := by
              have hx0_le : |x 0| ≤ 1 := abs_le.mpr (by simpa using (Witnesses.cube_eq_pi (m + 1) ▸ hK_sub hx) 0 (mem_univ 0))
              rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
            set t := |(1 - ε) * x 0| with ht_def
            have ht_lt1 : t < 1 := hx0_abs
            have hmem_slice : (fun i : Fin m => (1 - ε) * x i.succ) ∈ Kslice t := by
              have hcon : Fin.cons ((1 - ε) * x 0) (fun i : Fin m => (1 - ε) * x i.succ) = (1 - ε) • x := by
                ext k; refine Fin.cases (by simp) (fun i => by simp) k
              by_cases hsign : 0 ≤ (1 - ε) * x 0
              · rw [ht_def, abs_of_nonneg hsign]; change Fin.cons ((1 - ε) * x 0) _ ∈ K; rw [hcon]; exact hmem
              · rw [ht_def, abs_of_neg (lt_of_not_ge hsign), hslice_even]
                change Fin.cons ((1 - ε) * x 0) _ ∈ K; rw [hcon]; exact hmem
            -- If t = 0, use nestedness: Kslice (1/2) ⊆ Kslice 0 and vol = vol? Actually t = 0:
            -- Wait: Kslice 0 might be larger than Kslice (1/2)? NO! Kslice 0 = Kslice (1/2) by continuity?
            -- Actually if t = 0, pick t' ∈ (0, 1) and check: for ANY y ∈ Kslice 0, does y ∈ coordStrip j p?
            -- Let's check: (1 - ε) • x ∈ K and Fin.cons (1/2) 0 ∈ K? Not necessarily if 1/2 > b, wait b = 1 so Fin.cons (1/2) 0 ∈ K!
            -- Better: since Kslice (1/2) = coordStrip j p and 0 ∈ coordStrip j p, Fin.cons (1/2) 0 ∈ K!
            -- Even simpler: Kslice 0 is closed convex and vol(Kslice 0) ≤ 2^m * p? Wait: f(0) could be > p?
            -- NO! Since f is antitone and log-concave and f(t) = p on (0, 1), could f(0) > p?
            -- If y ∈ Kslice 0 and Fin.cons (1/2) 0 ∈ K, then for any θ ∈ (0, 1),
            -- (1 - θ) • Fin.cons 0 y + θ • Fin.cons (1/2) 0 = Fin.cons (θ/2) ((1 - θ) • y) ∈ K!
            -- So (1 - θ) • y ∈ Kslice (θ/2) = coordStrip j p for ALL θ ∈ (0, 1)!
            -- Taking θ → 0 gives y ∈ coordStrip j p!!
            have hhalf : Fin.cons (1 / 2 : ℝ) (0 : Space m) ∈ K := by
              have h0_strip : (0 : Space m) ∈ coordStrip j (volFrac K) :=
                ⟨by rw [Witnesses.cube_eq_pi]; intro i _; simp, by simp [hp_pos.le]⟩
              rw [← hall_slices (1 / 2) (by norm_num)] at h0_strip
              exact h0_strip
            by_cases ht0 : t = 0
            · -- Take convex combo with Fin.cons (1/2) 0 for any θ ∈ (0, 1):
              have h0_in : Fin.cons (0 : ℝ) (fun i : Fin m => (1 - ε) * x i.succ) ∈ K := by
                rw [ht0] at hmem_slice; exact hmem_slice
              have hθ_bound : ∀ θ : ℝ, 0 < θ → θ < 1 → (1 - θ) * |(1 - ε) * x j.succ| ≤ volFrac K := by
                intro θ hθ0 hθ1
                have hcomb : Fin.cons (θ / 2) ((1 - θ) • fun i : Fin m => (1 - ε) * x i.succ) ∈ K := by
                  have heq : Fin.cons (θ / 2) ((1 - θ) • fun i : Fin m => (1 - ε) * x i.succ) =
                      (1 - θ) • Fin.cons 0 (fun i : Fin m => (1 - ε) * x i.succ) + θ • Fin.cons (1 / 2) 0 := by
                    ext k; refine Fin.cases ?_ (fun i => ?_) k
                    · simp; ring
                    · simp
                  rw [heq]; exact hK.convex h0_in hhalf (by linarith) hθ0.le (by ring)
                have hmem' : (1 - θ) • (fun i : Fin m => (1 - ε) * x i.succ) ∈ coordStrip j (volFrac K) := by
                  rw [← hall_slices (θ / 2) ⟨by linarith, by linarith⟩]; exact hcomb
                have hle := hmem'.2
                rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - θ)] at hle
                exact hle
              by_contra hgt; push_neg at hgt
              -- Choose θ small enough that (1 - θ) * |(1-ε)*x j.succ| > volFrac K
              set A := |(1 - ε) * x j.succ|
              set θ := min (1 / 2) ((A - volFrac K) / (2 * A))
              have hA_pos : 0 < A := lt_trans hp_pos hgt
              have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
              have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
              have hθ_le : θ ≤ (A - volFrac K) / (2 * A) := min_le_right _ _
              have hmul : θ * A ≤ (A - volFrac K) / 2 := by
                have := (le_div_iff₀ (by linarith : 0 < 2 * A)).mp hθ_le; linarith
              linarith [hθ_bound θ hθ0 hθ1]
            · have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht0), ht_lt1⟩
              rw [hall_slices t ht_Ioo] at hmem_slice
              exact hmem_slice.2
          by_contra hgt; push_neg at hgt
          set A := |x j.succ|
          have hA_pos : 0 < A := lt_trans hp_pos hgt
          set ε := min (1 / 2) ((A - volFrac K) / (2 * A))
          have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
          have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
          have hε_le : ε ≤ (A - volFrac K) / (2 * A) := min_le_right _ _
          have hmul : ε * A ≤ (A - volFrac K) / 2 := by
            have := (le_div_iff₀ (by linarith : 0 < 2 * A)).mp hε_le; linarith
          have hbnd := hx_rest ε hε0 hε1
          rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)] at hbnd
          linarith
        · -- Reverse inclusion: coordStrip j.succ (volFrac K) ⊆ K!
          rintro ⟨hxQ, hxj⟩
          have hx_lim : Tendsto (fun k : ℕ => Fin.cons ((1 - 1 / ((k : ℝ) + 2)) * x 0)
              (fun i : Fin m => x i.succ)) atTop (𝓝 x) := by
            rw [tendsto_pi_nhds]
            intro k; refine Fin.cases ?_ (fun i => ?_) k
            · simp only [Fin.cons_zero]
              have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
                have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
                exact (this.comp (tendsto_add_atTop_nat 1)).congr fun k => by
                  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
              simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const (x 0)
            · simp only [Fin.cons_succ]; exact tendsto_const_nhds
          refine hK.compact.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall fun k => ?_)
          have hrest_strip : (fun i : Fin m => x i.succ) ∈ coordStrip j (volFrac K) := by
            refine ⟨?_, hxj⟩
            rw [Witnesses.cube_eq_pi]; intro i _
            exact (Witnesses.cube_eq_pi (m + 1) ▸ hxQ) i.succ (mem_univ _)
          have htk_lt1 : |(1 - 1 / ((k : ℝ) + 2)) * x 0| < 1 := by
            have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
            have h2 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
            have hx0_le : |x 0| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hxQ) 0 (mem_univ 0))
            rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
          set tk := |(1 - 1 / ((k : ℝ) + 2)) * x 0| with htk_def
          -- Pick s = max tk (1/2) ∈ (0, 1): Kslice s ⊆ Kslice tk!
          set s := max tk (1 / 2) with hs_def
          have hs_Ioo : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt htk_lt1 (by norm_num)⟩
          have hmem_s : (fun i : Fin m => x i.succ) ∈ Kslice s := by rw [hall_slices s hs_Ioo]; exact hrest_strip
          have hmem_tk : (fun i : Fin m => x i.succ) ∈ Kslice tk :=
            hslice_nested (abs_nonneg _) (le_max_left _ _) hmem_s
          by_cases hsign : 0 ≤ (1 - 1 / ((k : ℝ) + 2)) * x 0
          · rwa [htk_def, abs_of_nonneg hsign] at hmem_tk
          · rw [htk_def, abs_of_neg (lt_of_not_ge hsign), hslice_even] at hmem_tk
            exact hmem_tk
      · -- Case B: f =ᵃᵉ (Icc 0 (volFrac K)).indicator 1 -> K = coordStrip 0 (volFrac K)!
        have hdense_lt : ∀ t ∈ Ioo (0 : ℝ) (volFrac K), f t = 1 := by
          intro t ht
          have hpos : 0 < volume (Ioo t (volFrac K)) := by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith [ht.2])
          have hex : ∃ s ∈ Ioo t (volFrac K), f s = 1 := by
            by_contra hall; push_neg at hall
            have hsub : Ioo t (volFrac K) ⊆ {s ∈ Icc (0 : ℝ) 1 | f s ≠ (Icc (0 : ℝ) (volFrac K)).indicator (fun _ => 1) s} := by
              intro s hs
              have hsI : s ∈ Icc (0 : ℝ) (volFrac K) := ⟨le_trans ht.1.le hs.1.le, hs.2.le⟩
              refine ⟨⟨hsI.1, le_trans hsI.2 hp_le1⟩, ?_⟩
              simp [hsI, hall s hs]
            have hzero : volume {s ∈ Icc (0 : ℝ) 1 | f s ≠ (Icc (0 : ℝ) (volFrac K)).indicator (fun _ => 1) s} = 0 := by
              rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hind
              convert hind using 2; ext s; simp [not_imp, and_assoc]
            exact hpos.ne' (measure_mono_null hsub hzero)
          obtain ⟨s, hs, hfs⟩ := hex
          have hle1 : f s ≤ f t := hf_anti ⟨ht.1.le, le_trans ht.2.le hp_le1⟩
            ⟨le_trans ht.1.le hs.1.le, le_trans hs.2.le hp_le1⟩ hs.1.le
          exact le_antisymm (hf1 t ⟨ht.1.le, le_trans ht.2.le hp_le1⟩) (by linarith)
        have hdense_gt : ∀ t ∈ Ioo (volFrac K) 1, f t = 0 := by
          intro t ht
          have hpos : 0 < volume (Ioo (volFrac K) t) := by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith [ht.1])
          have hex : ∃ s ∈ Ioo (volFrac K) t, f s = 0 := by
            by_contra hall; push Not at hall
            have hsub : Ioo (volFrac K) t ⊆ {s ∈ Icc (0 : ℝ) 1 | f s ≠ (Icc (0 : ℝ) (volFrac K)).indicator (fun _ => 1) s} := by
              intro s hs
              have hnot : s ∉ Icc (0 : ℝ) (volFrac K) := fun h => by linarith [h.2, hs.1]
              refine ⟨⟨le_trans hp_pos.le hs.1.le, le_trans hs.2.le ht.2.le⟩, ?_⟩
              simp [hnot, hall s hs]
            have hzero : volume {s ∈ Icc (0 : ℝ) 1 | f s ≠ (Icc (0 : ℝ) (volFrac K)).indicator (fun _ => 1) s} = 0 := by
              rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hind
              convert hind using 2; ext s; simp [not_imp, and_assoc]
            exact hpos.ne' (measure_mono_null hsub hzero)
          obtain ⟨s, hs, hfs⟩ := hex
          have hle1 : f t ≤ f s := hf_anti ⟨le_trans hp_pos.le hs.1.le, le_trans hs.2.le ht.2.le⟩
            ⟨le_trans hp_pos.le ht.1.le, ht.2.le⟩ hs.2.le
          exact le_antisymm (by linarith) (hf0 t ⟨le_trans hp_pos.le ht.1.le, ht.2.le⟩)
        -- For every t ∈ (0, p), Kslice t = cube m; for every t ∈ (p, 1], Kslice t = ∅!
        have hb_ge_p : volFrac K ≤ b := by
          by_contra hlt; push Not at hlt
          set t' := (b + volFrac K) / 2 with ht'_def
          have ht'_Ioo : t' ∈ Ioo (0 : ℝ) (volFrac K) := ⟨by linarith, by linarith⟩
          have h1 := hdense_lt t' ht'_Ioo
          have hemp := hslice_empty t' ⟨ht'_Ioo.1.le, le_trans ht'_Ioo.2.le hp_le1⟩ (by linarith)
          simp [f, volFrac, vol, Measure.real, hemp] at h1
        have hslice_full : ∀ t ∈ Ico (0 : ℝ) (volFrac K), Kslice t = cube m := by
          intro t ht
          have hbody_t : ConvexBody (Kslice t) := hslice_body t ⟨ht.1, lt_of_lt_of_le ht.2 hb_ge_p⟩
          have hft1 : f t = 1 := by
            rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
            · set t' := volFrac K / 2 with ht'_def
              have hle := hf_anti ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith⟩ (by linarith : (0 : ℝ) ≤ t')
              have ht'1 := hdense_lt t' ⟨by linarith, by linarith⟩
              exact le_antisymm (hf1 0 ⟨le_rfl, zero_le_one⟩) (by linarith)
            · exact hdense_lt t ⟨ht_pos, ht.2⟩
          have hvol_eq : vol (Kslice t) = vol (cube m) := by
            rw [Witnesses.vol_cube]
            simp only [f, volFrac] at hft1
            have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
            exact (div_eq_one_iff_eq h2ne).mp hft1
          exact eq_of_subset_of_vol_eq (Witnesses.cube_symmBody m).toConvexBody hbody_t (hslice_sub t) hvol_eq
        have hslice_none : ∀ t ∈ Ioc (volFrac K) 1, Kslice t = ∅ := by
          intro t ht
          by_contra hne
          rw [← ne_eq, ← Set.nonempty_iff_ne_empty] at hne
          set t' := (volFrac K + t) / 2 with ht'_def
          have ht'_Ioo : t' ∈ Ioo (volFrac K) 1 := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
          have hbody' : ConvexBody (Kslice t') :=
            hslice_body_of_gt (le_trans hp_pos.le ht'_Ioo.1.le) (by linarith [ht.1]) hne
          have hft'_pos : 0 < f t' := div_pos hbody'.vol_pos (by positivity)
          have hft'_zero : f t' = 0 := hdense_gt t' ht'_Ioo
          linarith
        refine ⟨0, ?_⟩
        ext x
        constructor
        · intro hx
          refine ⟨hK_sub hx, ?_⟩
          by_contra hgt; push Not at hgt
          have hx0_le : |x 0| ≤ 1 := abs_le.mpr ((Witnesses.cube_eq_pi (m + 1) ▸ hK_sub hx) 0 (mem_univ 0))
          have hmem : (fun i : Fin m => x i.succ) ∈ Kslice |x 0| := by
            have hcon : Fin.cons (x 0) (fun i : Fin m => x i.succ) = x := by
              ext k; refine Fin.cases rfl (fun i => rfl) k
            by_cases hsign : 0 ≤ x 0
            · rw [abs_of_nonneg hsign]; change Fin.cons (x 0) _ ∈ K; rw [hcon]; exact hx
            · rw [abs_of_neg (lt_of_not_ge hsign), hslice_even]
              change Fin.cons (x 0) _ ∈ K; rw [hcon]; exact hx
          rw [hslice_none |x 0| ⟨hgt, hx0_le⟩] at hmem
          exact hmem
        · rintro ⟨hxQ, hx0⟩
          have hx_lim : Tendsto (fun k : ℕ => Fin.cons ((1 - 1 / ((k : ℝ) + 2)) * x 0)
              (fun i : Fin m => x i.succ)) atTop (𝓝 x) := by
            rw [tendsto_pi_nhds]
            intro k; refine Fin.cases ?_ (fun i => ?_) k
            · simp only [Fin.cons_zero]
              have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
                have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
                exact (this.comp (tendsto_add_atTop_nat 1)).congr fun k => by
                  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
              simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const (x 0)
            · simp only [Fin.cons_succ]; exact tendsto_const_nhds
          refine hK.compact.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall fun k => ?_)
          have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
          have h2 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
          set tk := |(1 - 1 / ((k : ℝ) + 2)) * x 0| with htk_def
          have htk_lt : tk < volFrac K := by
            rw [htk_def, abs_mul, abs_of_pos (by linarith)]; nlinarith
          have hrestQ : (fun i : Fin m => x i.succ) ∈ cube m := by
            rw [Witnesses.cube_eq_pi]; intro i _
            exact (Witnesses.cube_eq_pi (m + 1) ▸ hxQ) i.succ (mem_univ _)
          have hmem_tk : (fun i : Fin m => x i.succ) ∈ Kslice tk := by
            rw [hslice_full tk ⟨abs_nonneg _, htk_lt⟩]; exact hrestQ
          by_cases hsign : 0 ≤ (1 - 1 / ((k : ℝ) + 2)) * x 0
          · rwa [htk_def, abs_of_nonneg hsign] at hmem_tk
          · rw [htk_def, abs_of_neg (lt_of_not_ge hsign), hslice_even] at hmem_tk
            exact hmem_tk
    · -- Equality sufficiency (←)
      rintro ⟨i, hi⟩
      have hst := coordStrip_stats (by omega : 1 ≤ m + 1) i hp_pos hp_le1
      conv_lhs => rw [hi]
      exact hst.2.1

/-- **Theorem 1.4 (`th:strip`, §12).** -/
theorem theorem_1_4_proof :
    ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), ConvexBody K → K ⊆ cube n → Unconditional K →
      3 * meanSqRadius K ≤ (n : ℝ) - 1 + (volFrac K) ^ 2 ∧
      volFrac K * (1 - (volFrac K) ^ 2) ≤ missingTrace K ∧
      (3 * meanSqRadius K = (n : ℝ) - 1 + (volFrac K) ^ 2 ↔
        ∃ i : Fin n, K = coordStrip i (volFrac K)) ∧
      (missingTrace K = volFrac K * (1 - (volFrac K) ^ 2) ↔
        ∃ i : Fin n, K = coordStrip i (volFrac K)) := by
  intro n hn K hK hK_sub hU
  obtain ⟨hle, heq⟩ := strip_induction n hn K hK hK_sub hU
  have hp_pos : 0 < volFrac K := div_pos hK.vol_pos (by positivity)
  have htr := missingTrace_eq_volFrac_mul hK hK_sub
  refine ⟨hle, ?_, heq, ?_⟩
  · rw [htr]; nlinarith
  · rw [htr]
    constructor
    · intro h
      have h1 : 3 * meanSqRadius K = (n : ℝ) - 1 + (volFrac K) ^ 2 := by nlinarith
      exact heq.mp h1
    · intro h
      have h1 := heq.mpr h
      nlinarith

end CubeTV.Proofs.StripND
