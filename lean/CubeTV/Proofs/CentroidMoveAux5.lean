-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.FaceStrips
public import CubeTV.Inputs.Published
public import CubeTV.Proofs.CentroidMoveAux
public import CubeTV.Proofs.CentroidMoveAux2
public import CubeTV.Proofs.CentroidMoveAux3
public import CubeTV.Proofs.CentroidMoveAux4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeTV.Proofs.FaceStrips
open scoped ENNReal Topology
namespace CubeTV.Proofs.CentroidMove

/-! #### Pure Curvature Bound, Mixed Difference Bound -/

private lemma pairRetained_negLog_props {d : ℕ}
    {K : Set (Space (d + 2))} (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hsub : K ⊆ cube (d + 2))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t))
    (i : Fin (d + 2)) (j : Fin (d + 1)) :
    let V : ℝ × ℝ → ℝ := fun p => -Real.log (pairRetained K i j p.1 p.2)
    (∀ p ∈ Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16), 0 ≤ V p ∧ V p ≤ 64 * τ) ∧
    ConvexOn ℝ (Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) V ∧
    ContinuousOn V (Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32)) := by
  dsimp only
  have hKm : MeasurableSet K := hKcl.measurableSet
  let V : ℝ × ℝ → ℝ := fun p => -Real.log (pairRetained K i j p.1 p.2)
  have hVbd : ∀ p ∈ Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16), 0 ≤ V p ∧ V p ≤ 64 * τ := fun p hp => by
    have hge_f := pairRetained_interior_ge hKm hKcv hsub hτ0 hτ1 hge i j (x := p.1) (y := p.2)
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hp.2
    have hle_f := (pairRetained_bounds hsub i j p.1 p.2).2
    have hpos_f : 0 < pairRetained K i j p.1 p.2 := by linarith
    refine ⟨neg_nonneg.mpr (Real.log_nonpos hpos_f.le hle_f), ?_⟩
    calc -Real.log (pairRetained K i j p.1 p.2) ≤ -Real.log (1 - 32 * τ) := neg_le_neg (Real.log_le_log (by linarith) hge_f)
      _ ≤ 2 * (32 * τ) := neg_log_one_sub_le (by linarith) (by linarith)
      _ = 64 * τ := by ring
  have hVcv : ConvexOn ℝ (Icc (-(15 / 16 : ℝ)) (15 / 16) ×ˢ Icc (-(15 / 16 : ℝ)) (15 / 16)) V := by
    refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), fun p hp q hq c₁ c₂ hc₁ hc₂ hc12 => ?_⟩
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁0; · simp [show c₂ = 1 by linarith]
    rcases eq_or_lt_of_le hc₂ with rfl | hc₂0; · simp [show c₁ = 1 by linarith]
    have hc1_eq : c₁ = 1 - c₂ := by linarith
    subst hc1_eq; simp only [smul_eq_mul]
    have hlc := pairRetained_logConcave hKm hKcv hsub i j (x₁ := p.1) (y₁ := p.2) (x₂ := q.1) (y₂ := q.2) (θ := c₂) hc₂0 (by linarith)
    have hfp : 0 < pairRetained K i j p.1 p.2 := by
      linarith [pairRetained_interior_ge hKm hKcv hsub hτ0 hτ1 hge i j (x := p.1) (y := p.2)
        ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hp.2]
    have hfq : 0 < pairRetained K i j q.1 q.2 := by
      linarith [pairRetained_interior_ge hKm hKcv hsub hτ0 hτ1 hge i j (x := q.1) (y := q.2)
        ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ hq.2]
    have h1 := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hfp _) (Real.rpow_pos_of_pos hfq _)) hlc
    rw [Real.log_mul (Real.rpow_pos_of_pos hfp _).ne' (Real.rpow_pos_of_pos hfq _).ne', Real.log_rpow hfp, Real.log_rpow hfq] at h1
    dsimp only [V]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith
  have hVc : ContinuousOn V (Icc (-(29 / 32 : ℝ)) (29 / 32) ×ˢ Icc (-(29 / 32 : ℝ)) (29 / 32)) := by
    rw [Metric.continuousOn_iff]; intro p hp ε hε
    refine ⟨ε / (64 * (64 * τ) + 1), by positivity, fun q hq hd => ?_⟩
    rw [Real.dist_eq]; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have hlip := convexOn_2d_lipschitz (by linarith : (0 : ℝ) ≤ 64 * τ) hVcv hVbd hp hq
    have h1 : |q.1 - p.1| < ε / (64 * (64 * τ) + 1) := lt_of_le_of_lt (le_max_left _ _) hd
    have h2 : |q.2 - p.2| < ε / (64 * (64 * τ) + 1) := lt_of_le_of_lt (le_max_right _ _) hd
    have h3 : 32 * (64 * τ) * (|q.1 - p.1| + |q.2 - p.2|) ≤ 64 * (64 * τ) * (ε / (64 * (64 * τ) + 1)) := by nlinarith
    have h4 : 64 * (64 * τ) * (ε / (64 * (64 * τ) + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  exact ⟨hVbd, hVcv, hVc⟩

private lemma tri_kernel_segment_bound {U Ux Uy Uxx Uyy Uxy : ℝ → ℝ → ℝ}
    (hpart : ∀ x y, HasDerivAt (fun r => U r y) (Ux x y) x ∧ HasDerivAt (fun s => U x s) (Uy x y) y ∧
      HasDerivAt (fun r => Ux r y) (Uxx x y) x ∧ HasDerivAt (fun s => Ux x s) (Uxy x y) y ∧
      HasDerivAt (fun r => Uy r y) (Uxy x y) x ∧ HasDerivAt (fun s => Uy x s) (Uyy x y) y)
    (hUx_c : Continuous (fun p : ℝ × ℝ => Ux p.1 p.2))
    (hUy_c : Continuous (fun p : ℝ × ℝ => Uy p.1 p.2))
    (hUxx_c : Continuous (fun p : ℝ × ℝ => Uxx p.1 p.2))
    (hUyy_c : Continuous (fun p : ℝ × ℝ => Uyy p.1 p.2))
    (hUxy_c : Continuous (fun p : ℝ × ℝ => Uxy p.1 p.2))
    (y0 b : ℝ)
    (hg2_nn : ∀ x ∈ Icc (-(2 / 3 : ℝ)) (2 / 3),
      0 ≤ Uxx x (y0 + x * b) + 2 * b * Uxy x (y0 + x * b) + b ^ 2 * Uyy x (y0 + x * b)) :
    (5 / 48 : ℝ) * (∫ x in (-(9 / 16 : ℝ))..(9 / 16),
      (Uxx x (y0 + x * b) + 2 * b * Uxy x (y0 + x * b) + b ^ 2 * Uyy x (y0 + x * b))) ≤
      U (2 / 3) (y0 + (2 / 3) * b) + U (-(2 / 3)) (y0 + (-(2 / 3)) * b) - 2 * U 0 y0 := by
  let gs : ℝ → ℝ := fun x => U x (y0 + x * b)
  let gs' : ℝ → ℝ := fun x => Ux x (y0 + x * b) + b * Uy x (y0 + x * b)
  let g2 : ℝ → ℝ := fun x => Uxx x (y0 + x * b) + 2 * b * Uxy x (y0 + x * b) + b ^ 2 * Uyy x (y0 + x * b)
  have hgs1 : ∀ x, HasDerivAt gs (gs' x) x := fun x => by
    have h := directional_hasDerivAt_of_partials (fun u v => (hpart u v).1) (fun u v => (hpart u v).2.1)
      hUx_c hUy_c 0 y0 1 b x
    have heq : (fun t => U (0 + t * 1) (y0 + t * b)) = gs := by ext t; simp [gs]
    rw [heq] at h; convert h using 1; dsimp only [gs']; simp
  have hgs2 : ∀ x, HasDerivAt gs' (g2 x) x := fun x => by
    have h1 := directional_hasDerivAt_of_partials (fun u v => (hpart u v).2.2.1) (fun u v => (hpart u v).2.2.2.1)
      hUxx_c hUxy_c 0 y0 1 b x
    have h2 := (directional_hasDerivAt_of_partials (fun u v => (hpart u v).2.2.2.2.1) (fun u v => (hpart u v).2.2.2.2.2)
      hUxy_c hUyy_c 0 y0 1 b x).const_mul b
    have hsum : HasDerivAt gs' ((1 * Uxx (0 + x * 1) (y0 + x * b) + b * Uxy (0 + x * 1) (y0 + x * b)) +
        b * (1 * Uxy (0 + x * 1) (y0 + x * b) + b * Uyy (0 + x * 1) (y0 + x * b))) x := by
      simp only [mul_one, zero_add, one_mul] at h1 h2 ⊢
      exact h1.add h2
    simp only [mul_one, zero_add, one_mul] at hsum
    convert hsum using 1; dsimp only [g2]; ring
  have hg2_c : Continuous g2 := by
    have hl : Continuous (fun x => (x, y0 + x * b)) := continuous_id.prodMk (by fun_prop)
    exact ((hUxx_c.comp hl).add (continuous_const.mul (hUxy_c.comp hl))).add (continuous_const.mul (hUyy_c.comp hl))
  have htriR : (∫ x in (0 : ℝ)..(2 / 3), (2 / 3 - x) * g2 x) = gs (2 / 3) - gs 0 - (2 / 3) * gs' 0 := by
    have hd : ∀ x, HasDerivAt (fun t => (2 / 3 - t) * gs' t + gs t) ((2 / 3 - x) * g2 x) x := fun x => by
      have h0 : HasDerivAt (fun t : ℝ => 2 / 3 - t) (-1) x := by
        have := (hasDerivAt_const x (2 / 3 : ℝ)).sub (hasDerivAt_id x); rwa [zero_sub] at this
      convert (h0.mul (hgs2 x)).add (hgs1 x) using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 / 3) (f := fun t => (2 / 3 - t) * gs' t + gs t)
      (f' := fun x => (2 / 3 - x) * g2 x) (fun x _ => hd x) (((continuous_const.sub continuous_id).mul hg2_c).intervalIntegrable _ _)
    linarith
  have htriL : (∫ x in (-(2 / 3 : ℝ))..0, (2 / 3 + x) * g2 x) = gs (-(2 / 3)) - gs 0 + (2 / 3) * gs' 0 := by
    have hd : ∀ x, HasDerivAt (fun t => (2 / 3 + t) * gs' t - gs t) ((2 / 3 + x) * g2 x) x := fun x => by
      have h0 : HasDerivAt (fun t : ℝ => 2 / 3 + t) 1 x := by
        have := (hasDerivAt_const x (2 / 3 : ℝ)).add (hasDerivAt_id x); rwa [zero_add] at this
      convert (h0.mul (hgs2 x)).sub (hgs1 x) using 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -(2 / 3)) (b := 0) (f := fun t => (2 / 3 + t) * gs' t - gs t)
      (f' := fun x => (2 / 3 + x) * g2 x) (fun x _ => hd x) (((continuous_const.add continuous_id).mul hg2_c).intervalIntegrable _ _)
    linarith
  have hsplit : (∫ x in (-(9 / 16 : ℝ))..(9 / 16), g2 x) =
      (∫ x in (-(9 / 16 : ℝ))..0, g2 x) + (∫ x in (0 : ℝ)..(9 / 16), g2 x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hg2_c.intervalIntegrable _ _) (hg2_c.intervalIntegrable _ _)).symm
  have hL : (5 / 48 : ℝ) * (∫ x in (-(9 / 16 : ℝ))..0, g2 x) ≤ ∫ x in (-(2 / 3 : ℝ))..0, (2 / 3 + x) * g2 x := by
    rw [← intervalIntegral.integral_const_mul]
    have h1 : (∫ x in (-(9 / 16 : ℝ))..0, (5 / 48 : ℝ) * g2 x) ≤ ∫ x in (-(9 / 16 : ℝ))..0, (2 / 3 + x) * g2 x :=
      intervalIntegral.integral_mono_on (by norm_num) ((hg2_c.intervalIntegrable _ _).const_mul _)
        (((continuous_const.add continuous_id).mul hg2_c).intervalIntegrable _ _)
        fun x hx => mul_le_mul_of_nonneg_right (by linarith [hx.1]) (hg2_nn x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h2 : (∫ x in (-(9 / 16 : ℝ))..0, (2 / 3 + x) * g2 x) ≤ ∫ x in (-(2 / 3 : ℝ))..0, (2 / 3 + x) * g2 x := by
      have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((((continuous_const (y := (2 / 3 : ℝ))).add continuous_id).mul hg2_c).intervalIntegrable (-(2 / 3 : ℝ)) (-(9 / 16)))
        ((((continuous_const (y := (2 / 3 : ℝ))).add continuous_id).mul hg2_c).intervalIntegrable (-(9 / 16 : ℝ)) 0)
      have hnn : 0 ≤ ∫ x in (-(2 / 3 : ℝ))..(-(9 / 16)), (2 / 3 + x) * g2 x :=
        intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
          mul_nonneg (by linarith [hx.1]) (hg2_nn x ⟨hx.1, by linarith [hx.2]⟩)
      exact (le_add_of_nonneg_left hnn).trans ha.le
    exact h1.trans h2
  have hR : (5 / 48 : ℝ) * (∫ x in (0 : ℝ)..(9 / 16), g2 x) ≤ ∫ x in (0 : ℝ)..(2 / 3), (2 / 3 - x) * g2 x := by
    rw [← intervalIntegral.integral_const_mul]
    have h1 : (∫ x in (0 : ℝ)..(9 / 16), (5 / 48 : ℝ) * g2 x) ≤ ∫ x in (0 : ℝ)..(9 / 16), (2 / 3 - x) * g2 x :=
      intervalIntegral.integral_mono_on (by norm_num) ((hg2_c.intervalIntegrable _ _).const_mul _)
        (((continuous_const.sub continuous_id).mul hg2_c).intervalIntegrable _ _)
        fun x hx => mul_le_mul_of_nonneg_right (by linarith [hx.2]) (hg2_nn x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have h2 : (∫ x in (0 : ℝ)..(9 / 16), (2 / 3 - x) * g2 x) ≤ ∫ x in (0 : ℝ)..(2 / 3), (2 / 3 - x) * g2 x := by
      have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((((continuous_const (y := (2 / 3 : ℝ))).sub continuous_id).mul hg2_c).intervalIntegrable (0 : ℝ) (9 / 16))
        ((((continuous_const (y := (2 / 3 : ℝ))).sub continuous_id).mul hg2_c).intervalIntegrable (9 / 16 : ℝ) (2 / 3))
      have hnn : 0 ≤ ∫ x in (9 / 16 : ℝ)..(2 / 3), (2 / 3 - x) * g2 x :=
        intervalIntegral.integral_nonneg (by norm_num) fun x hx =>
          mul_nonneg (by linarith [hx.2]) (hg2_nn x ⟨by linarith [hx.1], hx.2⟩)
      exact (le_add_of_nonneg_right hnn).trans ha.le
    exact h1.trans h2
  have hgs0 : gs 0 = U 0 y0 := by simp [gs]
  change (5 / 48 : ℝ) * (∫ x in (-(9 / 16 : ℝ))..(9 / 16), g2 x) ≤ gs (2 / 3) + gs (-(2 / 3)) - 2 * U 0 y0
  linarith [hsplit, htriL, htriR, hgs0]

set_option maxHeartbeats 650000 in
private lemma integrate_segment_hessian {ys g2 Uxx Uyy : ℝ → ℝ → ℝ}
    {τ δ Δ_i Bmax : ℝ} {cost : ℝ → ℝ}
    (hBnn : 0 ≤ Bmax) (hτδ : 0 ≤ τ * δ)
    (hUxx_c : Continuous (fun p : ℝ × ℝ => Uxx p.1 p.2))
    (hUyy_c : Continuous (fun p : ℝ × ℝ => Uyy p.1 p.2))
    (hys_c : ContinuousOn (fun p : ℝ × ℝ => (p.1, ys p.2 p.1)) (Icc (-(9 / 16 : ℝ)) (9 / 16) ×ˢ Icc (1 / 8 : ℝ) (7 / 8)))
    (hg2_cont2 : ContinuousOn (fun p : ℝ × ℝ => g2 p.2 p.1) (Icc (-(9 / 16 : ℝ)) (9 / 16) ×ˢ Icc (1 / 8 : ℝ) (7 / 8)))
    (hcost : ContinuousOn cost (Icc (1 / 8 : ℝ) (7 / 8)))
    (hd_int : (∫ s in (1 / 8 : ℝ)..(7 / 8), cost s) ≤ 30 * Δ_i)
    (hg2_int : ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8), (∫ x in (-(9 / 16 : ℝ))..(9 / 16), g2 s x) ≤
      20 * (cost s + 8192 * τ * δ))
    (hcov_x : ∀ x ∈ Icc (-(9 / 16 : ℝ)) (9 / 16),
      (∫ y in (-(9 / 16 : ℝ))..(9 / 16), Uxx x y) ≤ 3 * ∫ s in (1 / 8 : ℝ)..(7 / 8), Uxx x (ys s x) ∧
      (∫ s in (1 / 8 : ℝ)..(7 / 8), Uyy x (ys s x)) ≤ (2 / 3) * (32 * (64 * τ)))
    (hpt_hess : ∀ x ∈ Icc (-(9 / 16 : ℝ)) (9 / 16), ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8),
      Uxx x (ys s x) ≤ 2 * g2 s x + 2 * Bmax * Uyy x (ys s x)) :
    (∫ x in (-(9 / 16 : ℝ))..(9 / 16), ∫ y in (-(9 / 16 : ℝ))..(9 / 16), Uxx x y) ≤
      6 * (600 * Δ_i + 163840 * τ * δ) +
        6 * Bmax * ((9 / 16 - -(9 / 16)) * ((2 / 3 : ℝ) * (32 * (64 * τ)))) := by
  have hI : Integrable (Function.uncurry fun x s => g2 s x)
      ((volume.restrict (Icc (-(9 / 16 : ℝ)) (9 / 16))).prod (volume.restrict (Icc (1 / 8 : ℝ) (7 / 8)))) := by
    rw [Measure.prod_restrict]
    exact hg2_cont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hswap_g2 : (∫ x in (-(9 / 16 : ℝ))..(9 / 16), ∫ s in (1 / 8 : ℝ)..(7 / 8), g2 s x) =
      ∫ s in (1 / 8 : ℝ)..(7 / 8), ∫ x in (-(9 / 16 : ℝ))..(9 / 16), g2 s x := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-(9 / 16 : ℝ)) ≤ 9 / 16),
      intervalIntegral.integral_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8), ← integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.integral_integral_swap hI
  have hI_g2 : (∫ s in (1 / 8 : ℝ)..(7 / 8), ∫ x in (-(9 / 16 : ℝ))..(9 / 16), g2 s x) ≤ 600 * Δ_i + 163840 * τ * δ := by
    have hIg : IntervalIntegrable (fun s => ∫ x in (-(9 / 16 : ℝ))..(9 / 16), g2 s x)
        volume (1 / 8) (7 / 8) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-(9 / 16 : ℝ)) ≤ 9 / 16),
        ← integral_Icc_eq_integral_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hI.integral_prod_right
    have hc := hcost.intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    have h := intervalIntegral.integral_mono_on (by norm_num) hIg
      ((hc.add (intervalIntegrable_const (c := 8192 * τ * δ))).const_mul 20) hg2_int
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h
    linarith only [h, hd_int, hτδ]
  have hI_lhs : (∫ x in (-(9 / 16 : ℝ))..(9 / 16), ∫ y in (-(9 / 16 : ℝ))..(9 / 16), Uxx x y) ≤
      6 * (∫ x in (-(9 / 16 : ℝ))..(9 / 16), ∫ s in (1 / 8 : ℝ)..(7 / 8), g2 s x) +
      6 * Bmax * (∫ x in (-(9 / 16 : ℝ))..(9 / 16), ((2 / 3 : ℝ) * (32 * (64 * τ)))) := by
    have hcont_1 : IntervalIntegrable (fun x => ∫ y in (-(9 / 16 : ℝ))..(9 / 16), Uxx x y)
        volume (-(9 / 16)) (9 / 16) := by
      have hU : Integrable (Function.uncurry Uxx)
          ((volume.restrict (Icc (-(9 / 16 : ℝ)) (9 / 16))).prod (volume.restrict (Icc (-(9 / 16 : ℝ)) (9 / 16)))) := by
        rw [Measure.prod_restrict]
        exact hUxx_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-(9 / 16 : ℝ)) ≤ 9 / 16),
        ← integral_Icc_eq_integral_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hU.integral_prod_left
    have hcont_2 : IntervalIntegrable (fun x => ∫ s in (1 / 8 : ℝ)..(7 / 8), g2 s x)
        volume (-(9 / 16)) (9 / 16) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8),
        ← integral_Icc_eq_integral_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hI.integral_prod_left
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hcont_2.const_mul 6) intervalIntegrable_const]
    refine intervalIntegral.integral_mono_on (by norm_num) hcont_1
      ((hcont_2.const_mul 6).add intervalIntegrable_const) fun x hx => ?_
    have hcx := hcov_x x hx
    have hIxx : ContinuousOn (fun s => Uxx x (ys s x)) (Icc (1 / 8 : ℝ) (7 / 8)) :=
      hUxx_c.comp_continuousOn (hys_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hx, hs⟩)
    have hIyy : ContinuousOn (fun s => Uyy x (ys s x)) (Icc (1 / 8 : ℝ) (7 / 8)) :=
      hUyy_c.comp_continuousOn (hys_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hx, hs⟩)
    have hIg2 : ContinuousOn (fun s => g2 s x) (Icc (1 / 8 : ℝ) (7 / 8)) :=
      hg2_cont2.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hx, hs⟩
    have hstep : (∫ s in (1 / 8 : ℝ)..(7 / 8), Uxx x (ys s x)) ≤
        2 * (∫ s in (1 / 8 : ℝ)..(7 / 8), g2 s x) + 2 * Bmax * (∫ s in (1 / 8 : ℝ)..(7 / 8), Uyy x (ys s x)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          (((hIg2.const_mul 2)).intervalIntegrable_of_Icc (by norm_num))
          (((hIyy.const_mul (2 * Bmax))).intervalIntegrable_of_Icc (by norm_num))]
      exact intervalIntegral.integral_mono_on (by norm_num)
        ((hIxx).intervalIntegrable_of_Icc (by norm_num))
        ((((hIg2.const_mul 2).add (hIyy.const_mul (2 * Bmax)))).intervalIntegrable_of_Icc (by norm_num))
        fun s hs => hpt_hess x hx s hs
    linarith only [hcx.1, hstep, mul_le_mul_of_nonneg_left hcx.2 hBnn]
  rw [hswap_g2, intervalIntegral.integral_const, smul_eq_mul] at hI_lhs
  linarith only [hI_lhs, hI_g2]

private lemma segment_curvature_continuous {S : Set (ℝ × ℝ)}
    {ys : ℝ → ℝ → ℝ} {bs : ℝ → ℝ} {Uxx Uyy Uxy : ℝ → ℝ → ℝ}
    (hys : ContinuousOn (fun p : ℝ × ℝ => (p.1, ys p.2 p.1)) S)
    (hb : ContinuousOn (fun p : ℝ × ℝ => bs p.2) S)
    (hxx : Continuous (fun p : ℝ × ℝ => Uxx p.1 p.2))
    (hyy : Continuous (fun p : ℝ × ℝ => Uyy p.1 p.2))
    (hxy : Continuous (fun p : ℝ × ℝ => Uxy p.1 p.2)) :
    ContinuousOn (fun p : ℝ × ℝ => Uxx p.1 (ys p.2 p.1) +
      2 * bs p.2 * Uxy p.1 (ys p.2 p.1) + (bs p.2) ^ 2 * Uyy p.1 (ys p.2 p.1)) S := by
  exact ((hxx.comp_continuousOn hys).add ((hb.const_mul 2).mul
    (hxy.comp_continuousOn hys))).add ((hb.pow 2).mul (hyy.comp_continuousOn hys))

set_option maxHeartbeats 1600000 in
private lemma mollify_2d_pure_curv_bound (hG : Inputs.Goel278G) {d : ℕ}
    {K : Set (Space (d + 2))} (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hsub : K ⊆ cube (d + 2))
    {τ δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 64)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t))
    (i : Fin (d + 2)) (j : Fin (d + 1)) :
    let k := i.succAbove j
    let V : ℝ × ℝ → ℝ := fun p => -Real.log (pairRetained K i j p.1 p.2)
    let Δ_i := ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K i t))) ∂Inputs.unifInterval
    (∫ x in (-(9 / 16 : ℝ))..(9 / 16), ∫ y in (-(9 / 16 : ℝ))..(9 / 16),
      moll2DKernel V (psiScaled'' δ) (psiScaled δ) x y) ≤
      (10 ^ 9 : ℝ) * (Δ_i + τ * (covY K i k) ^ 2 + τ * δ) := by
  dsimp only
  have hKm : MeasurableSet K := hKcl.measurableSet
  let k := i.succAbove j
  let V : ℝ × ℝ → ℝ := fun p => -Real.log (pairRetained K i j p.1 p.2)
  set Δ_i := ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K i t))) ∂Inputs.unifInterval
  obtain ⟨hVbd, hVcv, hVc⟩ := pairRetained_negLog_props hKcl hKcv hsub hτ0 hτ1 hge i j
  obtain ⟨hU_props, hpart, ⟨hUxx_c, hUyy_c, hUxy_c⟩, hpsd, hUyy_int⟩ := moll2D_basic (M := 64 * τ) (by linarith) hδ0 hδ1 hVcv hVbd
  obtain ⟨Qp, Qp', Qm, Qm', hQ, hQp'_c, hQm'_c, hcover, hd_int⟩ := quantile_pair_segment_estimates hG hKcl hKcv hsub hτ0 hτ1 hge i j
  let U := moll2DKernel V (psiScaled δ) (psiScaled δ)
  let Ux := moll2DKernel V (psiScaled' δ) (psiScaled δ)
  let Uy := moll2DKernel V (psiScaled δ) (psiScaled' δ)
  let Uxx := moll2DKernel V (psiScaled'' δ) (psiScaled δ)
  let Uyy := moll2DKernel V (psiScaled δ) (psiScaled'' δ)
  let Uxy := moll2DKernel V (psiScaled' δ) (psiScaled' δ)
  have hUx_c := moll2DKernel_continuous hVc (psiScaled_props hδ0).2.2.2.2.2.1 (psiScaled_props hδ0).2.2.2.2.1
  have hUy_c := moll2DKernel_continuous hVc (psiScaled_props hδ0).2.2.2.2.1 (psiScaled_props hδ0).2.2.2.2.2.1
  -- Segment map `ys s x = ((2/3 - x)/(4/3)) * Qm s + ((x + 2/3)/(4/3)) * Qp s`, slope `bs s = (3/4)*(Qp s - Qm s)`:
  let ys : ℝ → ℝ → ℝ := fun s x => ((2 / 3 - x) / (4 / 3)) * Qm s + ((x + 2 / 3) / (4 / 3)) * Qp s
  let bs : ℝ → ℝ := fun s => (3 / 4 : ℝ) * (Qp s - Qm s)
  have hys_eq : ∀ s x, ys s x = (Qp s + Qm s) / 2 + x * bs s := fun s x => by dsimp only [ys, bs]; ring
  have hys_in : ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8), ∀ x ∈ Icc (-(2 / 3 : ℝ)) (2 / 3),
      ys s x ∈ Icc (-(13 / 16 : ℝ)) (13 / 16) := fun s hs x hx => by
    have hp := (hQ s hs).1; have hm := (hQ s hs).2.1
    have hw1 : 0 ≤ (2 / 3 - x) / (4 / 3) := div_nonneg (by linarith [hx.2]) (by norm_num)
    have hw2 : 0 ≤ (x + 2 / 3) / (4 / 3) := div_nonneg (by linarith [hx.1]) (by norm_num)
    have hw12 : (2 / 3 - x) / (4 / 3) + (x + 2 / 3) / (4 / 3) = 1 := by ring
    dsimp only [ys]; exact ⟨by nlinarith [hp.1, hm.1], by nlinarith [hp.2, hm.2]⟩
  have hbs_sq : ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8), (bs s) ^ 2 ≤ 102000 * ((covY K i k) ^ 2 + Δ_i) := fun s hs => by
    have hdiff := (hQ s hs).2.2.2.2.2.2.2.2
    have hΔ_nn : 0 ≤ Δ_i := (convexOn_hinge_bounds (M := 2 * τ) (by linarith)
      (negLogSlice_convexOn hKm hKcv hsub i (by linarith) (hge i))
      (fun t ht => ⟨neg_nonneg.mpr (Real.log_nonpos (lt_of_lt_of_le (by linarith) (hge i t ht)).le (volFrac_le_one (sliceInCube_subset_cube hsub i t))),
        (neg_log_one_sub_le hτ0.le (by linarith)).trans' (neg_le_neg (Real.log_le_log (by linarith) (hge i t ht)))⟩)).2.2.1
    have h1 : |bs s| ≤ (3 / 4 : ℝ) * (6 * |covY K i k| + 300 * Real.sqrt Δ_i) := by
      dsimp only [bs]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]; linarith
    have h2 : (bs s) ^ 2 ≤ ((3 / 4 : ℝ) * (6 * |covY K i k| + 300 * Real.sqrt Δ_i)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (6 * |covY K i k| + 300 * Real.sqrt Δ_i) ^ 2 ≤ 2 * (6 * |covY K i k|) ^ 2 + 2 * (300 * Real.sqrt Δ_i) ^ 2 := by
      nlinarith [sq_nonneg (6 * |covY K i k| - 300 * Real.sqrt Δ_i)]
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hΔ_nn] at h3
    nlinarith [sq_nonneg (covY K i k), hΔ_nn]
  -- Directional 2nd derivative `g2 s x = Uxx + 2 bs Uxy + bs^2 Uyy` satisfies `∫_{-9/16}^{9/16} g2 s x ≤ 20 * d_δ s`:
  let g2 : ℝ → ℝ → ℝ := fun s x =>
    Uxx x (ys s x) + 2 * bs s * Uxy x (ys s x) + (bs s) ^ 2 * Uyy x (ys s x)
  have hg2_nn : ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8), ∀ x ∈ Icc (-(2 / 3 : ℝ)) (2 / 3), 0 ≤ g2 s x := fun s hs x hx => by
    have h := hpsd x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (ys s x) (hys_in s hs x hx) 1 (bs s)
    dsimp only [g2]; linarith
  have hg2_int : ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8),
      (∫ x in (-(9 / 16 : ℝ))..(9 / 16), g2 s x) ≤
        20 * (((V (2 / 3, Qp s) + V (-(2 / 3), Qm s)) / 2 - V (0, (Qp s + Qm s) / 2)) + 8192 * τ * δ) := by
    intro s hs
    have h548 := tri_kernel_segment_bound hpart hUx_c hUy_c hUxx_c hUyy_c hUxy_c ((Qp s + Qm s) / 2) (bs s)
      (fun x hx => by
        have h := hg2_nn s hs x hx
        dsimp only [g2] at h; rwa [hys_eq] at h)
    have hcongr : (∫ x in (-(9 / 16 : ℝ))..(9 / 16), g2 s x) =
        ∫ x in (-(9 / 16 : ℝ))..(9 / 16),
          (Uxx x ((Qp s + Qm s) / 2 + x * bs s) + 2 * bs s * Uxy x ((Qp s + Qm s) / 2 + x * bs s) +
            (bs s) ^ 2 * Uyy x ((Qp s + Qm s) / 2 + x * bs s)) :=
      intervalIntegral.integral_congr fun x _ => by dsimp only [g2]; rw [hys_eq]
    rw [← hcongr] at h548
    have h1eq : (Qp s + Qm s) / 2 + (2 / 3) * bs s = Qp s := by dsimp only [bs]; ring
    have h2eq : (Qp s + Qm s) / 2 + (-(2 / 3)) * bs s = Qm s := by dsimp only [bs]; ring
    rw [h1eq, h2eq] at h548
    have hp_in := (hQ s hs).1; have hm_in := (hQ s hs).2.1
    have hap1 := abs_le.mp (hU_props (2 / 3) (by norm_num) (Qp s) ⟨by linarith [hp_in.1], by linarith [hp_in.2]⟩).2.2
    have hap2 := abs_le.mp (hU_props (-(2 / 3)) (by norm_num) (Qm s) ⟨by linarith [hm_in.1], by linarith [hm_in.2]⟩).2.2
    have hap3 := abs_le.mp (hU_props 0 (by norm_num) ((Qp s + Qm s) / 2) ⟨by linarith [hp_in.1, hm_in.1], by linarith [hp_in.2, hm_in.2]⟩).2.2
    have hnn_int : 0 ≤ ∫ x in (-(9 / 16 : ℝ))..(9 / 16), g2 s x :=
      intervalIntegral.integral_nonneg (by norm_num) fun x hx => hg2_nn s hs x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith
  -- Change of variables & Fubini on `[-9/16, 9/16] × [1/8, 7/8]`:
  have hQp_c : ContinuousOn Qp (Icc (1 / 8 : ℝ) (7 / 8)) := fun s hs => (hQ s hs).2.2.2.2.2.2.1.continuousAt.continuousWithinAt
  have hQm_c : ContinuousOn Qm (Icc (1 / 8 : ℝ) (7 / 8)) := fun s hs => (hQ s hs).2.2.2.2.2.2.2.1.continuousAt.continuousWithinAt
  have hys_c : ContinuousOn (fun p : ℝ × ℝ => (p.1, ys p.2 p.1)) (Icc (-(9 / 16 : ℝ)) (9 / 16) ×ˢ Icc (1 / 8 : ℝ) (7 / 8)) :=
    by
      have hs : MapsTo Prod.snd (Icc (-(9 / 16 : ℝ)) (9 / 16) ×ˢ Icc (1 / 8 : ℝ) (7 / 8))
          (Icc (1 / 8 : ℝ) (7 / 8)) := fun _ h => h.2
      exact continuousOn_fst.prodMk
        ((((continuousOn_const.sub continuousOn_fst).div_const _).mul (hQm_c.comp continuousOn_snd hs)).add
         (((continuousOn_fst.add continuousOn_const).div_const _).mul (hQp_c.comp continuousOn_snd hs)))
  have hcov_x : ∀ x ∈ Icc (-(9 / 16 : ℝ)) (9 / 16),
      (∫ y in (-(9 / 16 : ℝ))..(9 / 16), Uxx x y) ≤ 3 * ∫ s in (1 / 8 : ℝ)..(7 / 8), Uxx x (ys s x) ∧
      (∫ s in (1 / 8 : ℝ)..(7 / 8), Uyy x (ys s x)) ≤ (2 / 3) * (32 * (64 * τ)) := by
    intro x hx
    let φ : ℝ → ℝ := fun s => ys s x
    let φ' : ℝ → ℝ := fun s => ((2 / 3 - x) / (4 / 3)) * Qm' s + ((x + 2 / 3) / (4 / 3)) * Qp' s
    have hw1 : 0 ≤ (2 / 3 - x) / (4 / 3) := div_nonneg (by linarith [hx.2]) (by norm_num)
    have hw2 : 0 ≤ (x + 2 / 3) / (4 / 3) := div_nonneg (by linarith [hx.1]) (by norm_num)
    have hw12 : (2 / 3 - x) / (4 / 3) + (x + 2 / 3) / (4 / 3) = 1 := by ring
    have hφd : ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8), HasDerivAt φ (φ' s) s := fun s hs =>
      ((hQ s hs).2.2.2.2.2.2.2.1.const_mul _).add ((hQ s hs).2.2.2.2.2.2.1.const_mul _)
    have hφ'c : ContinuousOn φ' (Icc (1 / 8 : ℝ) (7 / 8)) :=
      (hQm'_c.const_mul _).add (hQp'_c.const_mul _)
    have hφ'bd : ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8), (3 / 2 : ℝ) ≤ φ' s ∧ φ' s ≤ 3 := fun s hs => by
      have hp1 := (hQ s hs).2.2.1; have hp2 := (hQ s hs).2.2.2.1
      have hm1 := (hQ s hs).2.2.2.2.1; have hm2 := (hQ s hs).2.2.2.2.2.1
      dsimp only [φ']; exact ⟨by nlinarith, by nlinarith⟩
    have hφmono : MonotoneOn φ (Icc (1 / 8 : ℝ) (7 / 8)) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hφd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hφd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hφd s (interior_subset hs)).deriv]; linarith [(hφ'bd s (interior_subset hs)).1])
    have hUx_slice : Continuous (Uxx x) := hUxx_c.comp ((continuous_const (y := x)).prodMk continuous_id)
    have hUy_slice : Continuous (Uyy x) := hUyy_c.comp ((continuous_const (y := x)).prodMk continuous_id)
    have hcov1 := intervalIntegral_comp_mul_deriv_local (g := Uxx x) (a := 1 / 8) (b := 7 / 8) (by norm_num)
      hφd hφ'c hφmono hUx_slice.continuousOn
    have hcov2 := intervalIntegral_comp_mul_deriv_local (g := Uyy x) (a := 1 / 8) (b := 7 / 8) (by norm_num)
      hφd hφ'c hφmono hUy_slice.continuousOn
    have hUxx_nn : ∀ y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), 0 ≤ Uxx x y := fun y hy => by
      have := hpsd x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y hy 1 0; linarith
    have hUyy_nn : ∀ y ∈ Icc (-(13 / 16 : ℝ)) (13 / 16), 0 ≤ Uyy x y := fun y hy => by
      have := hpsd x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y hy 0 1; linarith
    have hc12 := hcover x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hφ18 : φ (1 / 8) ∈ Icc (-(13 / 16 : ℝ)) (13 / 16) := hys_in (1 / 8) (by norm_num) x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hφ78 : φ (7 / 8) ∈ Icc (-(13 / 16 : ℝ)) (13 / 16) := hys_in (7 / 8) (by norm_num) x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    constructor
    · have hsubI : (∫ y in (-(9 / 16 : ℝ))..(9 / 16), Uxx x y) ≤ ∫ y in φ (1 / 8)..φ (7 / 8), Uxx x y := by
        rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (hφmono (by norm_num) (by norm_num) (by norm_num)), ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_mono_set (hUx_slice.continuousOn.integrableOn_compact isCompact_Icc)
          (ae_restrict_mem measurableSet_Icc |>.mono fun y hy => hUxx_nn y ⟨hφ18.1.trans hy.1, hy.2.trans hφ78.2⟩)
          (ae_of_all _ fun y hy => ⟨hc12.1.trans hy.1, hy.2.trans hc12.2⟩)
      rw [← hcov1] at hsubI
      have h3 : (∫ s in (1 / 8 : ℝ)..(7 / 8), Uxx x (φ s) * φ' s) ≤ 3 * ∫ s in (1 / 8 : ℝ)..(7 / 8), Uxx x (φ s) := by
        rw [← intervalIntegral.integral_const_mul]
        have hUc : ContinuousOn (fun s => Uxx x (φ s)) (Icc (1 / 8 : ℝ) (7 / 8)) :=
          hUx_slice.comp_continuousOn (fun s hs => (hφd s hs).continuousAt.continuousWithinAt)
        exact intervalIntegral.integral_mono_on (by norm_num)
          ((hUc.mul hφ'c) |>.intervalIntegrable_of_Icc (by norm_num))
          ((hUc.const_mul 3) |>.intervalIntegrable_of_Icc (by norm_num))
          fun s hs => by
            have hnn := hUxx_nn (φ s) (hys_in s hs x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            exact (mul_le_mul_of_nonneg_left (hφ'bd s hs).2 hnn).trans_eq (mul_comm _ _)
      exact hsubI.trans h3
    · have h23 : (3 / 2 : ℝ) * (∫ s in (1 / 8 : ℝ)..(7 / 8), Uyy x (φ s)) ≤ ∫ s in (1 / 8 : ℝ)..(7 / 8), Uyy x (φ s) * φ' s := by
        rw [← intervalIntegral.integral_const_mul]
        have hUc : ContinuousOn (fun s => Uyy x (φ s)) (Icc (1 / 8 : ℝ) (7 / 8)) :=
          hUy_slice.comp_continuousOn (fun s hs => (hφd s hs).continuousAt.continuousWithinAt)
        exact intervalIntegral.integral_mono_on (by norm_num)
          ((hUc.const_mul (3 / 2)) |>.intervalIntegrable_of_Icc (by norm_num))
          ((hUc.mul hφ'c) |>.intervalIntegrable_of_Icc (by norm_num))
          fun s hs => by
            have hnn := hUyy_nn (φ s) (hys_in s hs x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
            rw [mul_comm (3 / 2 : ℝ)]; exact mul_le_mul_of_nonneg_left (hφ'bd s hs).1 hnn
      rw [hcov2] at h23
      have hsupI : (∫ y in φ (1 / 8)..φ (7 / 8), Uyy x y) ≤ ∫ y in (-(13 / 16 : ℝ))..(13 / 16), Uyy x y := by
        rw [intervalIntegral.integral_of_le (hφmono (by norm_num) (by norm_num) (by norm_num)), ← integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_mono_set (hUy_slice.continuousOn.integrableOn_compact isCompact_Icc)
          (ae_restrict_mem measurableSet_Icc |>.mono fun y hy => hUyy_nn y hy)
          (ae_of_all _ fun y hy => ⟨hφ18.1.trans hy.1, hy.2.trans hφ78.2⟩)
      have hbd := hUyy_int x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      linarith
  -- Combine via pointwise Hessian inequality `Uxx ≤ 2 * g2 + 2 * Bmax * Uyy`!
  set Bmax := 102000 * ((covY K i k) ^ 2 + Δ_i)
  have hpt_hess : ∀ x ∈ Icc (-(9 / 16 : ℝ)) (9 / 16), ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8),
      Uxx x (ys s x) ≤ 2 * g2 s x + 2 * Bmax * Uyy x (ys s x) := fun x hx s hs => by
    have h1 := hpsd x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (ys s x) (hys_in s hs x ⟨by linarith [hx.1], by linarith [hx.2]⟩) 1 (2 * bs s)
    have h2 := hpsd x ⟨by linarith [hx.1], by linarith [hx.2]⟩ (ys s x) (hys_in s hs x ⟨by linarith [hx.1], by linarith [hx.2]⟩) 0 1
    have hUyy_nn : 0 ≤ Uyy x (ys s x) := by linarith only [h2]
    have hb : bs s ^ 2 ≤ Bmax := hbs_sq s hs
    dsimp only [g2]
    linarith only [h1, mul_le_mul_of_nonneg_right hb hUyy_nn]
  -- Integrate over `s ∈ [1/8, 7/8]` and `x ∈ [-9/16, 9/16]`:
  have hg2_cont2 : ContinuousOn (fun p : ℝ × ℝ => g2 p.2 p.1) (Icc (-(9 / 16 : ℝ)) (9 / 16) ×ˢ Icc (1 / 8 : ℝ) (7 / 8)) := by
    have hbs_c : ContinuousOn (fun p : ℝ × ℝ => bs p.2) (Icc (-(9 / 16 : ℝ)) (9 / 16) ×ˢ Icc (1 / 8 : ℝ) (7 / 8)) :=
      by
        have hs : MapsTo Prod.snd (Icc (-(9 / 16 : ℝ)) (9 / 16) ×ˢ Icc (1 / 8 : ℝ) (7 / 8))
            (Icc (1 / 8 : ℝ) (7 / 8)) := fun _ h => h.2
        exact ((hQp_c.comp continuousOn_snd hs).sub (hQm_c.comp continuousOn_snd hs)).const_mul (3 / 4)
    exact segment_curvature_continuous (ys := ys) (bs := bs) (Uxx := Uxx) (Uyy := Uyy)
      (Uxy := Uxy) hys_c hbs_c hUxx_c hUyy_c hUxy_c
  let cost : ℝ → ℝ := fun s =>
    (V (2 / 3, Qp s) + V (-(2 / 3), Qm s)) / 2 - V (0, (Qp s + Qm s) / 2)
  have hcost : ContinuousOn cost (Icc (1 / 8 : ℝ) (7 / 8)) := by
    have h1 := hVc.comp ((continuousOn_const (c := (2 / 3 : ℝ))).prodMk hQp_c) fun s hs => ⟨by norm_num, ⟨by linarith [(hQ s hs).1.1], by linarith [(hQ s hs).1.2]⟩⟩
    have h2 := hVc.comp ((continuousOn_const (c := -(2 / 3 : ℝ))).prodMk hQm_c) fun s hs => ⟨by norm_num, ⟨by linarith [(hQ s hs).2.1.1], by linarith [(hQ s hs).2.1.2]⟩⟩
    have h3 := hVc.comp ((continuousOn_const (c := (0 : ℝ))).prodMk ((hQp_c.add hQm_c).div_const 2)) fun s hs =>
      ⟨by norm_num, show (Qp s + Qm s) / 2 ∈ Icc (-(29 / 32 : ℝ)) (29 / 32) from
        ⟨by linarith only [(hQ s hs).1.1, (hQ s hs).2.1.1],
         by linarith only [(hQ s hs).1.2, (hQ s hs).2.1.2]⟩⟩
    exact ((h1.add h2).div_const 2).sub h3
  have hΔ_nn : 0 ≤ Δ_i := (convexOn_hinge_bounds (M := 2 * τ) (by linarith)
    (negLogSlice_convexOn hKm hKcv hsub i (by linarith) (hge i))
    (fun t ht => ⟨neg_nonneg.mpr (Real.log_nonpos (lt_of_lt_of_le (by linarith) (hge i t ht)).le (volFrac_le_one (sliceInCube_subset_cube hsub i t))),
      (neg_log_one_sub_le hτ0.le (by linarith)).trans' (neg_le_neg (Real.log_le_log (by linarith) (hge i t ht)))⟩)).2.2.1
  have hBnn : 0 ≤ Bmax := by dsimp only [Bmax]; positivity
  have hI_lhs := integrate_segment_hessian (Uxx := Uxx) (Uyy := Uyy) (g2 := g2)
    (ys := ys) (Δ_i := Δ_i) hBnn (mul_nonneg hτ0.le hδ0.le)
    hUxx_c hUyy_c hys_c hg2_cont2 hcost hd_int hg2_int hcov_x hpt_hess
  dsimp only [Bmax] at hI_lhs
  linarith only [hI_lhs, hΔ_nn, mul_le_mul_of_nonneg_right hτ1 hΔ_nn,
    mul_nonneg hτ0.le (sq_nonneg (covY K i k)), mul_nonneg hτ0.le hδ0.le]

set_option maxHeartbeats 800000 in
lemma pairRetained_mixed_diff_bound (hG : Inputs.Goel278G) {d : ℕ}
    {K : Set (Space (d + 2))} (hKcl : IsClosed K) (hKcv : Convex ℝ K) (hsub : K ⊆ cube (d + 2))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10000)
    (hge : ∀ i : Fin (d + 2), ∀ t ∈ Ioo (-1 : ℝ) 1, 1 - τ ≤ volFrac (sliceInCube K i t))
    (i : Fin (d + 2)) (j : Fin (d + 1)) :
    let k := i.succAbove j
    let f : ℝ → ℝ → ℝ := pairRetained K i j
    let Δ : Fin (d + 2) → ℝ := fun a => ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K a t))) ∂Inputs.unifInterval
    ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ y ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
    ∀ x' ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ y' ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |f x y * f x' y' - f x y' * f x' y| ≤
        (10 ^ 9 : ℝ) * Real.sqrt ((Δ i + τ * (covY K i k) ^ 2) * (Δ k + τ * (covY K i k) ^ 2)) := by
  dsimp only
  have hKm : MeasurableSet K := hKcl.measurableSet
  let k := i.succAbove j
  let f : ℝ → ℝ → ℝ := pairRetained K i j
  let V : ℝ × ℝ → ℝ := fun p => -Real.log (f p.1 p.2)
  let Δ : Fin (d + 2) → ℝ := fun a => ∫ t, (3 * t ^ 2 - 1) * (-Real.log (volFrac (sliceInCube K a t))) ∂Inputs.unifInterval
  obtain ⟨hVbd, hVcv, hVc⟩ := pairRetained_negLog_props hKcl hKcv hsub hτ0 hτ1 hge i j
  -- Find swapped index `i'` with `k.succAbove i' = i`:
  obtain ⟨i', hswap⟩ := Fin.exists_succAbove_eq (i.succAbove_ne j).symm
  have hcov_symm : covY K k i = covY K i k := by
    unfold covY; refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hΔ_nn : ∀ a : Fin (d + 2), 0 ≤ Δ a := fun a =>
    (convexOn_hinge_bounds (M := 2 * τ) (by linarith)
      (negLogSlice_convexOn hKm hKcv hsub a (by linarith) (hge a))
      (fun t ht => ⟨neg_nonneg.mpr (Real.log_nonpos (lt_of_lt_of_le (by linarith) (hge a t ht)).le (volFrac_le_one (sliceInCube_subset_cube hsub a t))),
        (neg_log_one_sub_le hτ0.le (by linarith)).trans' (neg_le_neg (Real.log_le_log (by linarith) (hge a t ht)))⟩)).2.2.1
  intro x hx y hy x' hx' y' hy'
  -- Bound `|V(x,y) + V(x',y') - V(x,y') - V(x',y)|` for each `δ ∈ (0, 1/64]`:
  have hfor_δ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 64 →
      |V (x, y) + V (x', y') - V (x, y') - V (x', y)| ≤
        (10 ^ 9 : ℝ) * Real.sqrt ((Δ i + τ * (covY K i k) ^ 2 + τ * δ) * (Δ k + τ * (covY K i k) ^ 2 + τ * δ)) +
        16384 * τ * δ := by
    intro δ hδ0 hδ1
    obtain ⟨hU_props, hpart, ⟨hUxx_c, hUyy_c, hUxy_c⟩, hpsd, _⟩ := moll2D_basic (M := 64 * τ) (by linarith) hδ0 hδ1 hVcv hVbd
    let U := moll2DKernel V (psiScaled δ) (psiScaled δ)
    let Uxx := moll2DKernel V (psiScaled'' δ) (psiScaled δ)
    let Uyy := moll2DKernel V (psiScaled δ) (psiScaled'' δ)
    let Uxy := moll2DKernel V (psiScaled' δ) (psiScaled' δ)
    have hIxx := mollify_2d_pure_curv_bound hG hKcl hKcv hsub hτ0 hτ1 hδ0 hδ1 hge i j
    have hIyy_raw := mollify_2d_pure_curv_bound hG hKcl hKcv hsub hτ0 hτ1 hδ0 hδ1 hge k i'
    dsimp only at hIyy_raw; rw [hswap, hcov_symm] at hIyy_raw
    -- Identify `∫∫ Uyy = ∫∫ Uxx_{k, i'}` via `slice2_symm_volFrac` + `moll2DKernel_swap`:
    have hIyy : (∫ u in (-(9 / 16 : ℝ))..(9 / 16), ∫ v in (-(9 / 16 : ℝ))..(9 / 16), Uyy u v) ≤
        (10 ^ 9 : ℝ) * (Δ k + τ * (covY K i k) ^ 2 + τ * δ) := by
      let V' : ℝ × ℝ → ℝ := fun p => -Real.log (pairRetained K k i' p.1 p.2)
      have hUyy_eq : ∀ u v, Uyy u v = moll2DKernel V' (psiScaled'' δ) (psiScaled δ) v u := fun u v => by
        dsimp only [Uyy]
        rw [moll2DKernel_swap hVc (psiScaled_props hδ0).2.2.2.2.1 (psiScaled_props hδ0).2.2.2.2.2.2.1]
        unfold moll2DKernel
        refine intervalIntegral.integral_congr fun b _ => ?_; congr 1
        refine intervalIntegral.integral_congr fun a _ => ?_
        dsimp only [V, V', f, pairRetained]; rw [slice2_symm_volFrac hKm i j i' hswap a b]
      have hswap_int : (∫ u in (-(9 / 16 : ℝ))..(9 / 16), ∫ v in (-(9 / 16 : ℝ))..(9 / 16), Uyy u v) =
          ∫ v in (-(9 / 16 : ℝ))..(9 / 16), ∫ u in (-(9 / 16 : ℝ))..(9 / 16), Uyy u v := by
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-(9 / 16 : ℝ)) ≤ 9 / 16), ← integral_Icc_eq_integral_Ioc]
        have hI : Integrable (Function.uncurry Uyy)
            ((volume.restrict (Icc (-(9 / 16 : ℝ)) (9 / 16))).prod (volume.restrict (Icc (-(9 / 16 : ℝ)) (9 / 16)))) := by
          rw [Measure.prod_restrict]
          exact hUyy_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        exact MeasureTheory.integral_integral_swap hI
      rw [hswap_int]; simp_rw [hUyy_eq]; exact hIyy_raw
    -- Two FTCs: `U x y + U x' y' - U x y' - U x' y = ∫ u in x'..x, ∫ v in y'..y, Uxy u v`:
    have hftc2 : U x y + U x' y' - U x y' - U x' y = ∫ u in x'..x, ∫ v in y'..y, Uxy u v := by
      have h1 : U x y - U x' y = ∫ u in x'..x, moll2DKernel V (psiScaled' δ) (psiScaled δ) u y :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => U u y)
          (f' := fun u => moll2DKernel V (psiScaled' δ) (psiScaled δ) u y) (fun u _ => (hpart u y).1)
          (((moll2DKernel_continuous hVc (psiScaled_props hδ0).2.2.2.2.2.1 (psiScaled_props hδ0).2.2.2.2.1).comp
            (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
      have h2 : U x y' - U x' y' = ∫ u in x'..x, moll2DKernel V (psiScaled' δ) (psiScaled δ) u y' :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => U u y')
          (f' := fun u => moll2DKernel V (psiScaled' δ) (psiScaled δ) u y') (fun u _ => (hpart u y').1)
          (((moll2DKernel_continuous hVc (psiScaled_props hδ0).2.2.2.2.2.1 (psiScaled_props hδ0).2.2.2.2.1).comp
            (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)).symm
      have h3 : ∀ u, moll2DKernel V (psiScaled' δ) (psiScaled δ) u y - moll2DKernel V (psiScaled' δ) (psiScaled δ) u y' =
          ∫ v in y'..y, Uxy u v := fun u =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => moll2DKernel V (psiScaled' δ) (psiScaled δ) u v)
          (f' := fun v => Uxy u v) (fun v _ => (hpart u v).2.2.2.1)
          ((hUxy_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
      have hUx_c := moll2DKernel_continuous hVc (psiScaled_props hδ0).2.2.2.2.2.1 (psiScaled_props hδ0).2.2.2.2.1
      have hi1 : IntervalIntegrable (fun u => moll2DKernel V (psiScaled' δ) (psiScaled δ) u y) volume x' x :=
        (hUx_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun u => moll2DKernel V (psiScaled' δ) (psiScaled δ) u y') volume x' x :=
        (hUx_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      rw [show U x y + U x' y' - U x y' - U x' y = (U x y - U x' y) - (U x y' - U x' y') by ring,
        h1, h2, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun u _ => h3 u
    -- Bound `|∫_{x'}^x ∫_{y'}^y Uxy| ≤ ∫_{-9/16}^{9/16} ∫_{-9/16}^{9/16} |Uxy|`:
    have hrect_le : |U x y + U x' y' - U x y' - U x' y| ≤
        ∫ u in (-(9 / 16 : ℝ))..(9 / 16), ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v| := by
      rw [hftc2]
      have hinner_abs : ∀ u, |∫ v in y'..y, Uxy u v| ≤ ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v| := fun u => by
        have h1 : |∫ v in y'..y, Uxy u v| ≤ ∫ v in min y' y..max y' y, |Uxy u v| := by
          rcases le_total y' y with h | h
          · rw [min_eq_left h, max_eq_right h]; exact intervalIntegral.abs_integral_le_integral_abs h
          · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg]
            exact intervalIntegral.abs_integral_le_integral_abs h
        have h2 : (∫ v in min y' y..max y' y, |Uxy u v|) ≤ ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v| := by
          rw [intervalIntegral.integral_of_le (min_le_max), ← integral_Icc_eq_integral_Ioc,
            intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
          exact setIntegral_mono_set ((hUxy_c.comp (continuous_const.prodMk continuous_id)).abs.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall fun _ => abs_nonneg _)
            (ae_of_all _ fun v hv => ⟨by linarith [hv.1, le_min hy'.1 hy.1], by linarith [hv.2, max_le hy'.2 hy.2]⟩)
        exact h1.trans h2
      have h1 : |∫ u in x'..x, ∫ v in y'..y, Uxy u v| ≤ ∫ u in min x' x..max x' x, |∫ v in y'..y, Uxy u v| := by
        rcases le_total x' x with h | h
        · rw [min_eq_left h, max_eq_right h]; exact intervalIntegral.abs_integral_le_integral_abs h
        · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, abs_neg]
          exact intervalIntegral.abs_integral_le_integral_abs h
      have hcont_f : Continuous (fun u => ∫ v in y'..y, Uxy u v) := by
        have hrew : ∀ u, (∫ v in y'..y, Uxy u v) = moll2DKernel V (psiScaled' δ) (psiScaled δ) u y - moll2DKernel V (psiScaled' δ) (psiScaled δ) u y' := fun u =>
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => moll2DKernel V (psiScaled' δ) (psiScaled δ) u v)
            (f' := fun v => Uxy u v) (fun v _ => (hpart u v).2.2.2.1)
            ((hUxy_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        simp_rw [hrew]
        have hUx_c := moll2DKernel_continuous hVc (psiScaled_props hδ0).2.2.2.2.2.1 (psiScaled_props hδ0).2.2.2.2.1
        exact (hUx_c.comp (continuous_id.prodMk continuous_const)).sub (hUx_c.comp (continuous_id.prodMk continuous_const))
      have hcont_g : ContinuousOn (fun u => ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v|) (Icc (-(9 / 16 : ℝ)) (9 / 16)) := by
        have h1' : ∀ u, (∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v|) = ∫ v in Icc (-(9 / 16 : ℝ)) (9 / 16), |Uxy u v| := fun u => by
          rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
        obtain ⟨C1, hC1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          (hUxy_c.abs.continuousOn.mono (Set.subset_univ _))
        intro u₀ _; rw [ContinuousWithinAt]; simp_rw [h1']
        exact MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => C1)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun u _ => (hUxy_c.comp (continuous_const.prodMk continuous_id)).abs.aestronglyMeasurable)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => ae_restrict_mem measurableSet_Icc |>.mono fun v hv => hC1 (u, v) ⟨hu, hv⟩)
          (integrable_const C1)
          (ae_restrict_mem measurableSet_Icc |>.mono fun v _ => (hUxy_c.abs.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
      have h2 : (∫ u in min x' x..max x' x, |∫ v in y'..y, Uxy u v|) ≤
          ∫ u in min x' x..max x' x, ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v| :=
        intervalIntegral.integral_mono_on min_le_max (hcont_f.abs.intervalIntegrable _ _)
          (((hcont_g.mono (Icc_subset_Icc (by linarith [le_min hx'.1 hx.1]) (by linarith [max_le hx'.2 hx.2])))).intervalIntegrable_of_Icc min_le_max)
          fun u _ => hinner_abs u
      have h3 : (∫ u in min x' x..max x' x, ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v|) ≤
          ∫ u in (-(9 / 16 : ℝ))..(9 / 16), ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v| := by
        rw [intervalIntegral.integral_of_le min_le_max, ← integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
        exact setIntegral_mono_set (hcont_g.integrableOn_compact isCompact_Icc)
          (Eventually.of_forall fun u => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => abs_nonneg _)
          (ae_of_all _ fun u hu => ⟨by linarith [hu.1, le_min hx'.1 hx.1], by linarith [hu.2, max_le hx'.2 hx.2]⟩)
      exact (h1.trans h2).trans h3
    -- Cauchy-Schwarz via PSD Hessian `2 * R * |Uxy| ≤ R^2 * Uxx + Uyy` with `R = √(B / A)`!
    set A := (10 ^ 9 : ℝ) * (Δ i + τ * (covY K i k) ^ 2 + τ * δ)
    set B := (10 ^ 9 : ℝ) * (Δ k + τ * (covY K i k) ^ 2 + τ * δ)
    have hA : 0 < A := by dsimp only [A]; have := hΔ_nn i; positivity
    have hB : 0 < B := by dsimp only [B]; have := hΔ_nn k; positivity
    set R := Real.sqrt (B / A)
    have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hB hA)
    have h2R : 2 * R * (∫ u in (-(9 / 16 : ℝ))..(9 / 16), ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v|) ≤
        R ^ 2 * (∫ u in (-(9 / 16 : ℝ))..(9 / 16), ∫ v in (-(9 / 16 : ℝ))..(9 / 16), Uxx u v) +
        (∫ u in (-(9 / 16 : ℝ))..(9 / 16), ∫ v in (-(9 / 16 : ℝ))..(9 / 16), Uyy u v) := by
      have hcont_I : ∀ (G : ℝ → ℝ → ℝ), Continuous (fun p : ℝ × ℝ => G p.1 p.2) →
          ContinuousOn (fun u => ∫ v in (-(9 / 16 : ℝ))..(9 / 16), G u v) (Icc (-(9 / 16 : ℝ)) (9 / 16)) := fun G hGc => by
        have h1' : ∀ u, (∫ v in (-(9 / 16 : ℝ))..(9 / 16), G u v) = ∫ v in Icc (-(9 / 16 : ℝ)) (9 / 16), G u v := fun u => by
          rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
        obtain ⟨C1, hC1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hGc.continuousOn.mono (Set.subset_univ _))
        intro u₀ _; rw [ContinuousWithinAt]; simp_rw [h1']
        exact MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ => C1)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun u _ => (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => ae_restrict_mem measurableSet_Icc |>.mono fun v hv => hC1 (u, v) ⟨hu, hv⟩)
          (integrable_const C1)
          (ae_restrict_mem measurableSet_Icc |>.mono fun v _ => (hGc.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          ((((hcont_I Uxx hUxx_c).const_mul (R ^ 2))).intervalIntegrable_of_Icc (by norm_num))
          (((hcont_I Uyy hUyy_c)).intervalIntegrable_of_Icc (by norm_num))]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((((hcont_I (fun u v => |Uxy u v|) hUxy_c.abs).const_mul (2 * R))).intervalIntegrable_of_Icc (by norm_num))
        (((((hcont_I Uxx hUxx_c).const_mul (R ^ 2)).add (hcont_I Uyy hUyy_c))).intervalIntegrable_of_Icc (by norm_num))
        fun u hu => ?_
      have hi_xx : IntervalIntegrable (fun v => R ^ 2 * Uxx u v) volume (-(9 / 16 : ℝ)) (9 / 16) :=
        ((hUxx_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).const_mul (R ^ 2)
      have hi_yy : IntervalIntegrable (fun v => Uyy u v) volume (-(9 / 16 : ℝ)) (9 / 16) :=
        (hUyy_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi_xx hi_yy]
      exact intervalIntegral.integral_mono_on (by norm_num)
        (((hUxy_c.comp (continuous_const.prodMk continuous_id)).abs.intervalIntegrable _ _).const_mul _)
        ((((hUxx_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _).const_mul _).add
          ((hUyy_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _))
        fun v hv => by
          have hp1 := hpsd u ⟨by linarith [hu.1], by linarith [hu.2]⟩ v ⟨by linarith [hv.1], by linarith [hv.2]⟩ R 1
          have hp2 := hpsd u ⟨by linarith [hu.1], by linarith [hu.2]⟩ v ⟨by linarith [hv.1], by linarith [hv.2]⟩ R (-1)
          have habs : 2 * R * |Uxy u v| ≤ R ^ 2 * Uxx u v + Uyy u v := by
            rcases le_total 0 (Uxy u v) with h | h
            · rw [abs_of_nonneg h]; linarith
            · rw [abs_of_nonpos h]; linarith
          linarith
    have hAB_bd : (∫ u in (-(9 / 16 : ℝ))..(9 / 16), ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v|) ≤ Real.sqrt (A * B) := by
      have h1 : 2 * R * (∫ u in (-(9 / 16 : ℝ))..(9 / 16), ∫ v in (-(9 / 16 : ℝ))..(9 / 16), |Uxy u v|) ≤ R ^ 2 * A + B := by
        nlinarith [h2R, hIxx, hIyy, sq_nonneg R]
      have hR2 : R ^ 2 = B / A := Real.sq_sqrt (div_pos hB hA).le
      have hRA : R ^ 2 * A + B = 2 * B := by rw [hR2]; field_simp [hA.ne']; ring
      have hRB : 2 * B = 2 * R * Real.sqrt (A * B) := by
        rw [mul_assoc]; dsimp only [R]; rw [← Real.sqrt_mul (div_pos hB hA).le]
        have heq : B / A * (A * B) = B ^ 2 := by field_simp [hA.ne']
        rw [heq, Real.sqrt_sq hB.le]
      rw [hRA, hRB] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hAB_simp : Real.sqrt (A * B) =
        (10 ^ 9 : ℝ) * Real.sqrt ((Δ i + τ * (covY K i k) ^ 2 + τ * δ) * (Δ k + τ * (covY K i k) ^ 2 + τ * δ)) := by
      dsimp only [A, B]
      rw [show (10 ^ 9 : ℝ) * (Δ i + τ * (covY K i k) ^ 2 + τ * δ) * ((10 ^ 9 : ℝ) * (Δ k + τ * (covY K i k) ^ 2 + τ * δ)) =
          (10 ^ 9 : ℝ) ^ 2 * ((Δ i + τ * (covY K i k) ^ 2 + τ * δ) * (Δ k + τ * (covY K i k) ^ 2 + τ * δ)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have ha1 := abs_le.mp (hU_props x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩).2.2
    have ha2 := abs_le.mp (hU_props x' ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ y' ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).2.2
    have ha3 := abs_le.mp (hU_props x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y' ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).2.2
    have ha4 := abs_le.mp (hU_props x' ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ y ⟨by linarith [hy.1], by linarith [hy.2]⟩).2.2
    have hU_bd := abs_le.mp (hrect_le.trans (hAB_bd.trans_eq hAB_simp))
    rw [abs_le]; constructor <;> linarith
  -- Send `δ → 0⁺` via `δ_n = 1 / (64 * (n + 1))`!
  let δSeq : ℕ → ℝ := fun n => 1 / (64 * ((n : ℝ) + 1))
  have hδt : Tendsto δSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δSeq, one_div, mul_inv, mul_comm] using h1.const_mul (64 : ℝ)⁻¹
  have htend : Tendsto (fun n =>
      (10 ^ 9 : ℝ) * Real.sqrt ((Δ i + τ * (covY K i k) ^ 2 + τ * δSeq n) * (Δ k + τ * (covY K i k) ^ 2 + τ * δSeq n)) +
      16384 * τ * δSeq n) atTop
      (𝓝 ((10 ^ 9 : ℝ) * Real.sqrt ((Δ i + τ * (covY K i k) ^ 2 + τ * 0) * (Δ k + τ * (covY K i k) ^ 2 + τ * 0)) +
      16384 * τ * 0)) :=
    ((((Real.continuous_sqrt.tendsto _).comp
      ((tendsto_const_nhds.add (hδt.const_mul τ)).mul (tendsto_const_nhds.add (hδt.const_mul τ)))).const_mul (10 ^ 9 : ℝ)).add
      (hδt.const_mul (16384 * τ)))
  have hV_diff : |V (x, y) + V (x', y') - V (x, y') - V (x', y)| ≤
      (10 ^ 9 : ℝ) * Real.sqrt ((Δ i + τ * (covY K i k) ^ 2) * (Δ k + τ * (covY K i k) ^ 2)) := by
    have h0 := ge_of_tendsto' htend fun n => hfor_δ (δSeq n) (by dsimp only [δSeq]; positivity)
      (by dsimp only [δSeq]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa using h0
  -- Apply `exp_neg_lipschitz` to `f x y * f x' y' = exp(-(V(x,y)+V(x',y')))`!
  have hpos : ∀ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ v ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 < f u v := fun u hu v hv => by
    linarith [pairRetained_interior_ge hKm hKcv hsub hτ0 hτ1 hge i j (x := u) (y := v) ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩]
  have hfeq : ∀ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ∀ v ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), f u v = Real.exp (-V (u, v)) := fun u hu v hv => by
    dsimp only [V]; rw [neg_neg, Real.exp_log (hpos u hu v hv)]
  change |f x y * f x' y' - f x y' * f x' y| ≤ _
  rw [hfeq x hx y hy, hfeq x' hx' y' hy', hfeq x hx y' hy', hfeq x' hx' y hy,
    ← Real.exp_add, ← Real.exp_add, show -V (x, y) + -V (x', y') = -(V (x, y) + V (x', y')) by ring,
    show -V (x, y') + -V (x', y) = -(V (x, y') + V (x', y)) by ring]
  have h1 := exp_neg_lipschitz
    (add_nonneg (hVbd (x, y) ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩).1
      (hVbd (x', y') ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩).1)
    (add_nonneg (hVbd (x, y') ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩).1
      (hVbd (x', y) ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩).1)
  rw [show V (x, y) + V (x', y') - (V (x, y') + V (x', y)) = V (x, y) + V (x', y') - V (x, y') - V (x', y) by ring] at h1
  exact h1.trans hV_diff

end CubeTV.Proofs.CentroidMove
