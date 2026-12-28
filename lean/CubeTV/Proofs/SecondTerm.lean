-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeTV.Proofs.RowNormTV
public import CubeTV.Proofs.RowFitBody

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix
namespace CubeTV.Proofs.SecondTerm

/-!
# Section 11, Theorem 11.1 Part 1 (`th:second`): Sharp Second Term Under Central Symmetry

Assuming `Inputs.Goel278G`, there are absolute constants `c, C > 0` such that for every `n ≥ 1`
and every symmetric convex body `K ⊆ cube n`,
`2 * missingFrac K - 4 * (missingFrac K)^2 + c * distCube (unif K) - C * (missingFrac K)^3 ≤ missingTrace K`.
-/

/-! ### Section 1: Frobenius norm, elementary log bounds, and spectral identities -/

private def frobSq {m : ℕ} (A : Mat m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2

private def frob {m : ℕ} (A : Mat m) : ℝ :=
  Real.sqrt (frobSq A)

private lemma frobSq_nonneg {m : ℕ} (A : Mat m) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frob_nonneg {m : ℕ} (A : Mat m) : 0 ≤ frob A :=
  Real.sqrt_nonneg _

private lemma frob_sq {m : ℕ} (A : Mat m) : (frob A) ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

private lemma frobSq_transpose {m : ℕ} (A : Mat m) : frobSq Aᵀ = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  rfl

private lemma frob_transpose {m : ℕ} (A : Mat m) : frob Aᵀ = frob A := by
  unfold frob
  rw [frobSq_transpose]

private lemma frobSq_neg {m : ℕ} (A : Mat m) : frobSq (-A) = frobSq A := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma frobSq_add_le {m : ℕ} (A B : Mat m) :
    frobSq (A + B) ≤ 2 * frobSq A + 2 * frobSq B := by
  unfold frobSq
  calc ∑ i : Fin m, ∑ j : Fin m, ((A + B) i j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin m, (2 * (A i j) ^ 2 + 2 * (B i j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          simp only [Matrix.add_apply]
          nlinarith [sq_nonneg (A i j - B i j)]
    _ = 2 * (∑ i : Fin m, ∑ j : Fin m, (A i j) ^ 2) +
          2 * (∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma frob_add_le {m : ℕ} (A B : Mat m) : frob (A + B) ≤ frob A + frob B := by
  have h1 : (∑ i : Fin m, ∑ j : Fin m, A i j * B i j) ≤ frob A * frob B := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    have hrew : ∀ (g : Fin m → Fin m → ℝ),
        (∑ p : Fin m × Fin m, g p.1 p.2) = ∑ i : Fin m, ∑ j : Fin m, g i j := fun g =>
      Fintype.sum_prod_type _
    rw [hrew (fun i j => A i j * B i j), hrew (fun i j => (A i j) ^ 2),
      hrew (fun i j => (B i j) ^ 2)] at hcs
    have hsq : (∑ i : Fin m, ∑ j : Fin m, A i j * B i j) ^ 2 ≤ (frob A * frob B) ^ 2 := by
      rw [mul_pow, frob_sq, frob_sq]
      exact hcs
    have hnn : 0 ≤ frob A * frob B := mul_nonneg (frob_nonneg A) (frob_nonneg B)
    nlinarith [sq_nonneg ((∑ i : Fin m, ∑ j : Fin m, A i j * B i j) - frob A * frob B)]
  have hexp : frobSq (A + B) = frobSq A + 2 * (∑ i : Fin m, ∑ j : Fin m, A i j * B i j) + frobSq B := by
    unfold frobSq
    have hpt : ∀ i j : Fin m, ((A + B) i j) ^ 2 = (A i j) ^ 2 + 2 * (A i j * B i j) + (B i j) ^ 2 := by
      intro i j; simp only [Matrix.add_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : frobSq (A + B) ≤ (frob A + frob B) ^ 2 := by
    rw [hexp]
    have hA := frob_sq A
    have hB := frob_sq B
    nlinarith
  calc frob (A + B) = Real.sqrt (frobSq (A + B)) := rfl
    _ ≤ Real.sqrt ((frob A + frob B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frob A + frob B := Real.sqrt_sq (add_nonneg (frob_nonneg A) (frob_nonneg B))

private lemma frobSq_mul_le {m : ℕ} (A B : Mat m) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  unfold frobSq
  calc ∑ i : Fin m, ∑ j : Fin m, ((A * B) i j) ^ 2
      ≤ ∑ i : Fin m, ∑ j : Fin m,
          ((∑ k : Fin m, (A i k) ^ 2) * (∑ k : Fin m, (B k j) ^ 2)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    _ = (∑ i : Fin m, ∑ k : Fin m, (A i k) ^ 2) *
          (∑ j : Fin m, ∑ k : Fin m, (B k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin m, ∑ k : Fin m, (A i k) ^ 2) *
          (∑ k : Fin m, ∑ j : Fin m, (B k j) ^ 2) := by
        congr 1
        exact Finset.sum_comm

private lemma frob_mul_le {m : ℕ} (A B : Mat m) :
    frob (A * B) ≤ frob A * frob B := by
  unfold frob
  rw [← Real.sqrt_mul (frobSq_nonneg A)]
  exact Real.sqrt_le_sqrt (frobSq_mul_le A B)

private lemma abs_trace_mul_le {m : ℕ} (A B : Mat m) :
    |(A * B).trace| ≤ frob A * frob B := by
  have htr : (A * B).trace = ∑ p : Fin m × Fin m, A p.1 p.2 * B p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact (Fintype.sum_prod_type (fun p : Fin m × Fin m => A p.1 p.2 * B p.2 p.1)).symm
  rw [htr]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
    (fun p => A p.1 p.2) (fun p => B p.2 p.1)
  have hA : (∑ p : Fin m × Fin m, (A p.1 p.2) ^ 2) = frobSq A := Fintype.sum_prod_type _
  have hB : (∑ p : Fin m × Fin m, (B p.2 p.1) ^ 2) = frobSq B := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hA, hB] at hcs
  have hsq : |∑ p : Fin m × Fin m, A p.1 p.2 * B p.2 p.1| ^ 2 ≤ (frob A * frob B) ^ 2 := by
    rw [sq_abs, mul_pow, frob_sq, frob_sq]
    exact hcs
  have hnn : 0 ≤ frob A * frob B := mul_nonneg (frob_nonneg A) (frob_nonneg B)
  nlinarith [abs_nonneg (∑ p : Fin m × Fin m, A p.1 p.2 * B p.2 p.1)]

private lemma trace_mul_self_of_symm {m : ℕ} {A : Mat m} (hA : Aᵀ = A) :
    (A * A).trace = frobSq A := by
  rw [Matrix.trace, frobSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : A j i = A i j := by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using this
  rw [hji, sq]

private lemma posDef_of_symm_frob_sub_one_le {m : ℕ} {A : Mat m}
    (hA : Aᵀ = A) (hf : frob (A - 1) ≤ 1 / 2) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    have := congrFun (congrFun hA i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
  · intro x hx
    have hx_pos : 0 < sqNorm x := by
      have hex : ∃ i : Fin m, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      rcases hex with ⟨i, hi⟩
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
    set E : Mat m := A - 1
    have hdot : star x ⬝ᵥ A.mulVec x = sqNorm x + ∑ p : Fin m × Fin m, E p.1 p.2 * (x p.1 * x p.2) := by
      have hA_eq : A = 1 + E := by ext i j; simp [E]
      rw [hA_eq, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
      have h1 : star x ⬝ᵥ x = sqNorm x := by
        simp [dotProduct, sqNorm, sq]
      have h2 : star x ⬝ᵥ E.mulVec x = ∑ p : Fin m × Fin m, E p.1 p.2 * (x p.1 * x p.2) := by
        rw [Fintype.sum_prod_type]
        simp only [dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m))
      (fun p => E p.1 p.2) (fun p => x p.1 * x p.2)
    have hE_sum : (∑ p : Fin m × Fin m, (E p.1 p.2) ^ 2) = frobSq E := Fintype.sum_prod_type _
    have hx_sum : (∑ p : Fin m × Fin m, (x p.1 * x p.2) ^ 2) = (sqNorm x) ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sq]; rfl
    rw [hE_sum, hx_sum] at hcs
    have hfE_sq : frobSq E ≤ 1 / 4 := by
      have := frob_sq E
      nlinarith [frob_nonneg E]
    have herr_sq : (∑ p : Fin m × Fin m, E p.1 p.2 * (x p.1 * x p.2)) ^ 2 ≤ (sqNorm x / 2) ^ 2 := by
      calc (∑ p : Fin m × Fin m, E p.1 p.2 * (x p.1 * x p.2)) ^ 2
          ≤ frobSq E * (sqNorm x) ^ 2 := hcs
        _ ≤ (1 / 4 : ℝ) * (sqNorm x) ^ 2 :=
            mul_le_mul_of_nonneg_right hfE_sq (sq_nonneg _)
        _ = (sqNorm x / 2) ^ 2 := by ring
    have herr : -(sqNorm x / 2) ≤ ∑ p : Fin m × Fin m, E p.1 p.2 * (x p.1 * x p.2) := by
      nlinarith [sq_nonneg ((∑ p : Fin m × Fin m, E p.1 p.2 * (x p.1 * x p.2)) + sqNorm x / 2)]
    rw [hdot]
    linarith

private lemma frobSq_sub_one_eq_sum_eig_sq {m : ℕ} {A : Mat m} (hA : A.PosDef) :
    frobSq (A - 1) = ∑ i : Fin m, (hA.isHermitian.eigenvalues i - 1) ^ 2 := by
  let U : Mat m := (hA.isHermitian.eigenvectorUnitary : Mat m)
  let ev : Fin m → ℝ := hA.isHermitian.eigenvalues
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := mul_eq_one_comm.mp hU1
  have hspec : A = U * Matrix.diagonal ev * Uᵀ := by
    have hs := hA.isHermitian.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hs
  have hsub : A - 1 = U * Matrix.diagonal (fun i => ev i - 1) * Uᵀ := by
    have hdiag : Matrix.diagonal (fun i => ev i - 1) = Matrix.diagonal ev - 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1, ← hspec]
  have hsymm : (A - 1)ᵀ = A - 1 := by
    ext i j
    have hAt : Aᵀ = A := by
      ext a b
      have := congrFun (congrFun hA.isHermitian a) b
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this
    have h1 := congrFun (congrFun hAt i) j
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_apply]
    simpa [Matrix.transpose_apply] using congrArg (· - (1 : Mat m) i j) h1
  rw [← trace_mul_self_of_symm hsymm, hsub]
  have hmul : (U * Matrix.diagonal (fun i => ev i - 1) * Uᵀ) *
      (U * Matrix.diagonal (fun i => ev i - 1) * Uᵀ) =
      U * Matrix.diagonal (fun i => (ev i - 1) ^ 2) * Uᵀ := by
    have hdiag2 : Matrix.diagonal (fun i => ev i - 1) * Matrix.diagonal (fun i => ev i - 1) =
        Matrix.diagonal (fun i => (ev i - 1) ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    calc (U * Matrix.diagonal (fun i => ev i - 1) * Uᵀ) *
          (U * Matrix.diagonal (fun i => ev i - 1) * Uᵀ)
        = U * Matrix.diagonal (fun i => ev i - 1) * (Uᵀ * U) *
            Matrix.diagonal (fun i => ev i - 1) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ev i - 1) * Matrix.diagonal (fun i => ev i - 1)) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (ev i - 1) ^ 2) * Uᵀ := by rw [hdiag2]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma log_one_add_ge_cubic {x : ℝ} (hx : |x| ≤ 1 / 2) :
    x - x ^ 2 / 2 - |x| ^ 3 ≤ Real.log (1 + x) := by
  have hx1 : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ 1 / 2 := (abs_le.mp hx).2
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
    let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
    have hg_deriv : ∀ t : ℝ, 0 < 1 + t → HasDerivAt g (1 / (1 + t) - (1 - t)) t := by
      intro t hpos
      have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa [one_div] using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne'
      have hd2 : HasDerivAt (fun s => s - s ^ 2 / 2) (1 - t) t := by
        have h := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
        have hfun : (id - fun x : ℝ => x ^ 2 / 2) = fun s => s - s ^ 2 / 2 := rfl
        rw [hfun] at h
        convert h using 1; ring
      exact hd1.sub hd2
    have hmono : MonotoneOn g (Icc 0 (1 / 2 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact (ContinuousOn.log (continuousOn_const.add continuousOn_id)
          (fun t ht => by simp; linarith [ht.1])).sub
          (continuousOn_id.sub ((continuousOn_pow 2).div_const 2))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hpos : 0 < 1 + t := by linarith [ht.1]
        rw [(hg_deriv t hpos).deriv]
        have hcalc : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
          field_simp [hpos.ne']; ring
        rw [hcalc]
        positivity
    have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨h0, hx2⟩ h0
    simp only [g, add_zero, Real.log_one, sub_zero, zero_pow (by omega : 2 ≠ 0), zero_div] at hge
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg h0 3
    linarith
  · rw [abs_of_neg h0]
    let g : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3)
    have hg_deriv : ∀ t : ℝ, 0 < 1 + t → HasDerivAt g (1 / (1 + t) - (1 - t + 3 * t ^ 2)) t := by
      intro t hpos
      have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa [one_div] using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne'
      have hd2 : HasDerivAt (fun s => s - s ^ 2 / 2 + s ^ 3) (1 - t + 3 * t ^ 2) t := by
        have h := ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add (hasDerivAt_pow 3 t)
        have hfun : ((id - fun x : ℝ => x ^ 2 / 2) + fun x => x ^ 3) = fun s => s - s ^ 2 / 2 + s ^ 3 := rfl
        rw [hfun] at h
        convert h using 1; ring
      exact hd1.sub hd2
    have hanti : AntitoneOn g (Icc (-(1 / 2 : ℝ)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0) ?_ ?_ ?_
      · exact (ContinuousOn.log (continuousOn_const.add continuousOn_id)
          (fun t ht => by simp; linarith [ht.1])).sub
          ((continuousOn_id.sub ((continuousOn_pow 2).div_const 2)).add (continuousOn_pow 3))
      · intro t ht
        rw [interior_Icc] at ht
        exact (hg_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hpos : 0 < 1 + t := by linarith [ht.1]
        rw [(hg_deriv t hpos).deriv]
        have hcalc : 1 / (1 + t) - (1 - t + 3 * t ^ 2) = -(t ^ 2 * (2 + 3 * t)) / (1 + t) := by
          field_simp [hpos.ne']; ring
        rw [hcalc]
        have hnum : 0 ≤ t ^ 2 * (2 + 3 * t) := mul_nonneg (sq_nonneg t) (by linarith [ht.1])
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    have hge := hanti ⟨hx1, h0.le⟩ ⟨by norm_num, le_rfl⟩ h0.le
    simp only [g, add_zero, Real.log_one, sub_zero, zero_pow (by omega : 2 ≠ 0),
      zero_pow (by omega : 3 ≠ 0), zero_div] at hge
    have hneg3 : (-x) ^ 3 = -x ^ 3 := by ring
    rw [hneg3]
    linarith

private lemma abs_log_one_add_sub_le_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h1 : Real.log (1 + x) ≤ x := by
    have hpos : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have h2 := log_one_add_ge_cubic hx
  have h3 : |x| ^ 3 ≤ x ^ 2 / 2 := by
    have : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [abs_nonneg x]
  rw [abs_le]
  exact ⟨by linarith, by nlinarith [sq_nonneg x]⟩

private lemma log_one_sub_le_quad {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Real.log (1 - a) ≤ -a - a ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2 / 2
  have hg_deriv : ∀ t : ℝ, 0 < 1 - t → HasDerivAt g (-1 / (1 - t) + (1 + t)) t := by
    intro t hpos
    have hd1 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [neg_div] using ((hasDerivAt_id t).const_sub (1 : ℝ)).log hpos.ne'
    have h := (hd1.add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)
    have hfun : (((fun s => Real.log (1 - s)) + id) + fun x : ℝ => x ^ 2 / 2) = g := rfl
    rw [hfun] at h
    convert h using 1; ring
  have hanti : AntitoneOn g (Icc 0 a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a) ?_ ?_ ?_
    · exact ((ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        (fun t ht => by simp; linarith [ht.2])).add continuousOn_id).add ((continuousOn_pow 2).div_const 2)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t (by linarith [ht.2])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      rw [(hg_deriv t hpos).deriv]
      have hcalc : -1 / (1 - t) + (1 + t) = -(t ^ 2) / (1 - t) := by
        field_simp [hpos.ne']; ring
      rw [hcalc]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) hpos.le
  have hle := hanti ⟨le_rfl, ha0⟩ ⟨ha0, le_rfl⟩ ha0
  simp only [g, sub_zero, Real.log_one, add_zero, zero_pow (by omega : 2 ≠ 0), zero_div] at hle
  linarith

private lemma abs_log_sub_log_le_two {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x - y| := by
  have h1 : ∀ a b : ℝ, 1 / 2 ≤ a → 1 / 2 ≤ b → Real.log a - Real.log b ≤ 2 * |a - b| := by
    intro a b ha hb
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    rw [← Real.log_div ha0.ne' hb0.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have hdiv : a / b - 1 = (a - b) / b := by field_simp [hb0.ne']
    rw [hdiv] at hle
    rcases le_or_gt 0 (a - b) with hab | hab
    · rw [abs_of_nonneg hab]
      have : (a - b) / b ≤ 2 * (a - b) := by rw [div_le_iff₀ hb0]; nlinarith
      linarith
    · have : (a - b) / b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hab.le hb0.le
      linarith [abs_nonneg (a - b)]
  rw [abs_le]
  refine ⟨?_, h1 x y hx hy⟩
  have := h1 y x hy hx
  rw [abs_sub_comm] at this
  linarith

private lemma abs_log_det_sub_trace_sub_n_le {m : ℕ} {A : Mat m}
    (hA : A.PosDef) (hf : frob (A - 1) ≤ 1 / 2) :
    |Real.log A.det - (A.trace - (m : ℝ))| ≤ frobSq (A - 1) := by
  let ev : Fin m → ℝ := hA.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := fun i => hA.eigenvalues_pos i
  have hdet : A.det = ∏ i, ev i := by simpa [ev] using hA.isHermitian.det_eq_prod_eigenvalues
  have htr : A.trace = ∑ i, ev i := by simpa [ev] using hA.isHermitian.trace_eq_sum_eigenvalues
  have hsq : frobSq (A - 1) = ∑ i, (ev i - 1) ^ 2 := frobSq_sub_one_eq_sum_eig_sq hA
  have htr_sub : A.trace - (m : ℝ) = ∑ i : Fin m, (ev i - 1) := by
    rw [htr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  rw [hdet, Real.log_prod (fun i _ => (hev_pos i).ne'), htr_sub, ← Finset.sum_sub_distrib, hsq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi_sq : (ev i - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    calc (ev i - 1) ^ 2 ≤ ∑ j : Fin m, (ev j - 1) ^ 2 :=
          Finset.single_le_sum (f := fun j => (ev j - 1) ^ 2)
            (fun j _ => sq_nonneg (ev j - 1)) (Finset.mem_univ i)
      _ = frobSq (A - 1) := hsq.symm
      _ = (frob (A - 1)) ^ 2 := (frob_sq _).symm
      _ ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [frob_nonneg (A - 1)]
  have hi_abs : |ev i - 1| ≤ 1 / 2 := by
    rw [← sq_abs] at hi_sq
    nlinarith [abs_nonneg (ev i - 1)]
  simpa [add_sub_cancel] using abs_log_one_add_sub_le_sq hi_abs

private lemma log_det_ge_trace_sub_half_frobSq {m : ℕ} {A : Mat m}
    (hA : A.PosDef) (hf : frob (A - 1) ≤ 1 / 2) :
    (A.trace - (m : ℝ)) - (1 / 2 : ℝ) * frobSq (A - 1) - (frob (A - 1)) ^ 3 ≤ Real.log A.det := by
  let ev : Fin m → ℝ := hA.isHermitian.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := fun i => hA.eigenvalues_pos i
  have hdet : A.det = ∏ i, ev i := by simpa [ev] using hA.isHermitian.det_eq_prod_eigenvalues
  have htr : A.trace = ∑ i, ev i := by simpa [ev] using hA.isHermitian.trace_eq_sum_eigenvalues
  have hsq : frobSq (A - 1) = ∑ i, (ev i - 1) ^ 2 := frobSq_sub_one_eq_sum_eig_sq hA
  have htr_sub : A.trace - (m : ℝ) = ∑ i : Fin m, (ev i - 1) := by
    rw [htr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hi_le : ∀ i : Fin m, |ev i - 1| ≤ frob (A - 1) := by
    intro i
    have h1 : |ev i - 1| ^ 2 ≤ (frob (A - 1)) ^ 2 := by
      rw [sq_abs, frob_sq, hsq]
      exact Finset.single_le_sum (f := fun j => (ev j - 1) ^ 2)
        (fun j _ => sq_nonneg (ev j - 1)) (Finset.mem_univ i)
    nlinarith [abs_nonneg (ev i - 1), frob_nonneg (A - 1)]
  have hsum_cub : (∑ i : Fin m, |ev i - 1| ^ 3) ≤ (frob (A - 1)) ^ 3 := by
    calc ∑ i : Fin m, |ev i - 1| ^ 3
        = ∑ i : Fin m, |ev i - 1| * (ev i - 1) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ, sq_abs]; ring
      _ ≤ ∑ i : Fin m, frob (A - 1) * (ev i - 1) ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi_le i) (sq_nonneg _)
      _ = frob (A - 1) * frobSq (A - 1) := by rw [← Finset.mul_sum, ← hsq]
      _ = (frob (A - 1)) ^ 3 := by rw [← frob_sq]; ring
  rw [hdet, Real.log_prod (fun i _ => (hev_pos i).ne')]
  have hpt : ∀ i : Fin m,
      (ev i - 1) - (ev i - 1) ^ 2 / 2 - |ev i - 1| ^ 3 ≤ Real.log (ev i) := fun i => by
    have hi_half : |ev i - 1| ≤ 1 / 2 := (hi_le i).trans hf
    simpa [add_sub_cancel] using log_one_add_ge_cubic hi_half
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← htr_sub, ← hsq] at hsum
  linarith

/-! ### Section 2: Measure helpers on the cube and basic body properties -/

private def mu1 : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

private instance mu1_isProbabilityMeasure : IsProbabilityMeasure mu1 := by
  constructor
  rw [mu1, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
    show (1 : ℝ) - (-1) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

private lemma integral_mu1 (f : ℝ → ℝ) :
    (∫ t, f t ∂mu1) = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, f t := by
  rw [mu1, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma integral_mu1_pow (k : ℕ) :
    (∫ t : ℝ, t ^ k ∂mu1) =
      ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (2 * ((k : ℝ) + 1)) := by
  rw [integral_mu1, integral_pow]
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma integral_mu1_pow_zero : (∫ t : ℝ, t ^ 0 ∂mu1) = 1 := by
  rw [integral_mu1_pow 0]; norm_num

private lemma integral_mu1_pow_one : (∫ t : ℝ, t ^ 1 ∂mu1) = 0 := by
  rw [integral_mu1_pow 1]; norm_num

private lemma integral_mu1_pow_two : (∫ t : ℝ, t ^ 2 ∂mu1) = 1 / 3 := by
  have h := integral_mu1_pow 2; norm_num at h; exact h

private lemma integral_mu1_pow_three : (∫ t : ℝ, t ^ 3 ∂mu1) = 0 := by
  rw [integral_mu1_pow 3]; norm_num

private lemma integral_mu1_pow_four : (∫ t : ℝ, t ^ 4 ∂mu1) = 1 / 5 := by
  have h := integral_mu1_pow 4; norm_num at h; exact h

private lemma integral_mu1_neg (f : ℝ → ℝ) :
    (∫ t, f (-t) ∂mu1) = ∫ t, f t ∂mu1 := by
  rw [integral_mu1, integral_mu1, intervalIntegral.integral_comp_neg]
  norm_num

private lemma mu1_real_apply (s : Set ℝ) :
    mu1.real s = (2 : ℝ)⁻¹ * volume.real (s ∩ Icc (-1 : ℝ) 1) := by
  rw [mu1, measureReal_ennreal_smul_apply, measureReal_restrict_apply' measurableSet_Icc,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma mu1_one_sub_abs_lt {c : ℝ} (hc : 0 ≤ c) :
    mu1.real {t : ℝ | 1 - |t| < c} ≤ c := by
  rcases le_or_gt 1 c with hc1 | hc1
  · calc mu1.real {t : ℝ | 1 - |t| < c}
        ≤ mu1.real Set.univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ c := hc1
  · let U : Set ℝ := Ico (-1 : ℝ) (-(1 - c)) ∪ Ioc (1 - c) 1
    have hsub : {t : ℝ | 1 - |t| < c} ∩ Icc (-1 : ℝ) 1 ⊆ U := by
      rintro t ⟨ht_lt, ht1, ht2⟩
      simp only [mem_ofPred_eq] at ht_lt
      rcases lt_or_ge t (-(1 - c)) with hleft | hleft
      · exact Or.inl ⟨ht1, hleft⟩
      · refine Or.inr ⟨?_, ht2⟩
        by_contra hright
        push Not at hright
        have habs : |t| ≤ 1 - c := abs_le.mpr ⟨hleft, hright⟩
        linarith
    have hU_sub : U ⊆ Icc (-1 : ℝ) 1 := by
      rintro t (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    have hU_fin : volume U ≠ ⊤ :=
      measure_ne_top_of_subset hU_sub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rw [mu1_real_apply]
    have hvol : volume.real ({t : ℝ | 1 - |t| < c} ∩ Icc (-1 : ℝ) 1) ≤ 2 * c := by
      calc volume.real ({t : ℝ | 1 - |t| < c} ∩ Icc (-1 : ℝ) 1)
          ≤ volume.real U := measureReal_mono hsub hU_fin
        _ ≤ volume.real (Ico (-1 : ℝ) (-(1 - c))) + volume.real (Ioc (1 - c) 1) :=
            measureReal_union_le _ _
        _ = max (-(1 - c) - (-1)) 0 + max (1 - (1 - c)) 0 := by
            rw [Real.volume_real_Ico, Real.volume_real_Ioc]
        _ = 2 * c := by
            rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    linarith

private lemma mu1_Ioc_eq {t₀ : ℝ} (ht1 : -1 ≤ t₀) (ht2 : t₀ ≤ 1) :
    mu1.real (Ioc t₀ 1) = (1 - t₀) / 2 := by
  have hsub : Ioc t₀ 1 ⊆ Icc (-1 : ℝ) 1 := fun t ht => ⟨le_trans ht1 ht.1.le, ht.2⟩
  rw [mu1_real_apply, inter_eq_self_of_subset_left hsub, Real.volume_real_Ioc,
    max_eq_left (by linarith)]
  ring

private lemma mu1_Ico_eq {t₀ : ℝ} (ht1 : -1 ≤ t₀) (ht2 : t₀ ≤ 1) :
    mu1.real (Ico (-1 : ℝ) t₀) = (t₀ + 1) / 2 := by
  have hsub : Ico (-1 : ℝ) t₀ ⊆ Icc (-1 : ℝ) 1 := fun t ht => ⟨ht.1, le_trans ht.2.le ht2⟩
  rw [mu1_real_apply, inter_eq_self_of_subset_left hsub, Real.volume_real_Ico,
    max_eq_left (by linarith)]
  ring

private lemma measurableSet_cube (m : ℕ) : MeasurableSet (cube m) :=
  (Witnesses.cube_symmBody m).compact.isClosed.measurableSet

private lemma mem_cube_iff {m : ℕ} {x : Space m} :
    x ∈ cube m ↔ ∀ i : Fin m, |x i| ≤ 1 := by
  simp only [cube, mem_Icc, Pi.le_def, abs_le]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private lemma ae_mu1_mem : ∀ᵐ s ∂mu1, s ∈ Icc (-1 : ℝ) 1 := by
  rw [ae_iff, mu1, smul_apply, Measure.restrict_apply' measurableSet_Icc]
  have h : {a : ℝ | a ∉ Icc (-1 : ℝ) 1} ∩ Icc (-1 : ℝ) 1 = ∅ := by ext a; simp
  rw [h, measure_empty, smul_zero]

private lemma ae_cubeProb_mem (m : ℕ) : ∀ᵐ x ∂(cubeProb m), x ∈ cube m := by
  rw [ae_iff, cubeProb, smul_apply, Measure.restrict_apply' (measurableSet_cube m)]
  have h : {a : Space m | a ∉ cube m} ∩ cube m = ∅ := by ext a; simp
  rw [h, measure_empty, smul_zero]

private lemma cubeProb_eq_pi (m : ℕ) :
    Measure.pi (fun _ : Fin m => mu1) = cubeProb m := by
  refine Measure.pi_eq fun s hs => ?_
  rw [cubeProb, smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    Witnesses.cube_eq_pi, ← Set.pi_inter_distrib, volume_pi_pi]
  have hpow : ((2 : ℝ≥0∞) ^ m)⁻¹ = ∏ _i : Fin m, (2 : ℝ≥0∞)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mu1, smul_apply, smul_eq_mul, Measure.restrict_apply (hs i)]

private lemma measurePreserving_split {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
      (cubeProb (n + 1)) (mu1.prod (cubeProb n)) := by
  have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ) (fun _ => mu1) i
  simpa only [cubeProb_eq_pi] using h

private lemma measurable_insertNth {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun p : ℝ × Space n => (i.insertNth p.1 p.2 : Space (n + 1))) := by
  have h := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.measurable
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    using h

private lemma integral_split {n : ℕ} (i : Fin (n + 1)) (g : Space (n + 1) → ℝ) :
    (∫ x, g x ∂(cubeProb (n + 1))) =
      ∫ p : ℝ × Space n, g (i.insertNth p.1 p.2) ∂(mu1.prod (cubeProb n)) := by
  have h := (measurePreserving_split i).symm.integral_comp' g
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    using h.symm

private lemma integral_mul_unif_cube {m : ℕ} (f : Space m → ℝ) :
    (∫ x, f x * unif (cube m) x) = ∫ x, f x ∂(cubeProb m) := by
  have hfun : (fun x => f x * unif (cube m) x) =
      (cube m).indicator (fun x => ((2 : ℝ) ^ m)⁻¹ * f x) := by
    ext x
    by_cases hx : x ∈ cube m
    · simp [unif, hx, Witnesses.vol_cube, mul_comm]
    · simp [unif, hx]
  rw [hfun, MeasureTheory.integral_indicator (measurableSet_cube m), integral_const_mul,
    cubeProb, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]

private lemma unif_cube_neg {m : ℕ} (x : Space m) :
    unif (cube m) (-x) = unif (cube m) x := by
  have hmem : -x ∈ cube m ↔ x ∈ cube m := by
    simp only [mem_cube_iff, Pi.neg_apply, abs_neg]
  by_cases hx : x ∈ cube m
  · simp [unif, hx, hmem.mpr hx]
  · simp [unif, hx, mt hmem.mp hx]

private lemma integral_neg_cubeProb {m : ℕ} (f : Space m → ℝ) :
    (∫ x, f (-x) ∂(cubeProb m)) = ∫ x, f x ∂(cubeProb m) := by
  rw [← integral_mul_unif_cube, ← integral_mul_unif_cube]
  have h1 : (fun x => f (-x) * unif (cube m) x) = (fun x => f (-x) * unif (cube m) (-x)) := by
    ext x; rw [unif_cube_neg]
  rw [h1, integral_neg_eq_self (fun x => f x * unif (cube m) x) volume]

private lemma integrable_of_continuous_cubeProb {m : ℕ} {f : Space m → ℝ} (hf : Continuous f) :
    Integrable f (cubeProb m) :=
  (hf.continuousOn.integrableOn_compact (Witnesses.cube_symmBody m).compact).smul_measure
    (ENNReal.inv_ne_top.mpr (pow_ne_zero m (by simp)))

private lemma integrable_of_continuous_mu1 {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f mu1 :=
  hf.integrableOn_Icc.smul_measure (ENNReal.inv_ne_top.mpr (by simp))

private lemma integrable_mul_unif {m : ℕ} {K : Set (Space m)} (hK : ConvexBody K)
    {h : Space m → ℝ} (hh : Continuous h) :
    Integrable (fun y => h y * unif K y) := by
  have hfun : (fun y => h y * unif K y) = K.indicator (fun y => (vol K)⁻¹ * h y) := by
    ext y; by_cases hy : y ∈ K <;> simp [unif, hy, mul_comm]
  rw [hfun, integrable_indicator_iff hK.compact.isClosed.measurableSet]
  exact (continuous_const.mul hh).continuousOn.integrableOn_compact hK.compact

private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [DecidableEq ι] (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [DecidableEq ι] (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_local t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hat]

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x => (f x) ^ 2) μ)
    (hg : Integrable (fun x => (g x) ^ 2) μ) (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * ∫ x, (g x) ^ 2 ∂μ := by
  set A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  set B : ℝ := ∫ x, f x * g x ∂μ
  set C : ℝ := ∫ x, (g x) ^ 2 ∂μ
  have hq : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) + (g x) ^ 2 := by
      ext x; ring
    have hint1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hf.const_mul _
    have hint2 : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul _
    have hint12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) μ := hint1.add hint2
    rw [hexp, integral_add hint12 hg, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · rw [← hA_eq] at hq ⊢
    by_contra hB
    push Not at hB
    have hB_ne : B ≠ 0 := by intro h0; rw [h0] at hB; linarith
    have hval := hq (-(C + 1) / (2 * B))
    have hsimp : 0 * (-(C + 1) / (2 * B)) ^ 2 + 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
      field_simp [hB_ne]; ring
    linarith
  · have hval := hq (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hval
    rcases hval with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private def linForm {m : ℕ} (v x : Space m) : ℝ :=
  ∑ j : Fin m, v j * x j

private lemma continuous_linForm {m : ℕ} (v : Space m) : Continuous (linForm v) := by
  unfold linForm; fun_prop

private lemma linForm_insertNth_zero {n : ℕ} (v : Space (n + 1)) (t : ℝ) (y : Space n) :
    linForm v ((0 : Fin (n + 1)).insertNth t y) =
      v 0 * t + linForm (fun j : Fin n => v j.succ) y := by
  unfold linForm
  rw [Fin.sum_univ_succ, Fin.insertNth_apply_same]
  rfl

private lemma sqNorm_succ {n : ℕ} (v : Space (n + 1)) :
    sqNorm v = (v 0) ^ 2 + sqNorm (fun j : Fin n => v j.succ) := by
  unfold sqNorm
  exact Fin.sum_univ_succ fun j => (v j) ^ 2

private lemma integral_linForm_pow_succ (n k : ℕ) (v : Space (n + 1)) :
    (∫ x, (linForm v x) ^ k ∂(cubeProb (n + 1))) =
      ∑ r ∈ Finset.range (k + 1),
        ((k.choose r : ℝ) * (v 0) ^ r * ∫ t : ℝ, t ^ r ∂mu1) *
          ∫ y : Space n, (linForm (fun j => v j.succ) y) ^ (k - r) ∂(cubeProb n) := by
  let v' : Space n := fun j => v j.succ
  rw [integral_split (0 : Fin (n + 1))]
  have hexp : (fun p : ℝ × Space n => (linForm v ((0 : Fin (n + 1)).insertNth p.1 p.2)) ^ k) =
      (fun p : ℝ × Space n =>
        ∑ r ∈ Finset.range (k + 1),
          ((k.choose r : ℝ) * (v 0) ^ r * p.1 ^ r) * (linForm v' p.2) ^ (k - r)) := by
    ext p
    rw [linForm_insertNth_zero, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_pow]; ring
  have hint_r : ∀ r ∈ Finset.range (k + 1),
      Integrable (fun p : ℝ × Space n =>
        ((k.choose r : ℝ) * (v 0) ^ r * p.1 ^ r) * (linForm v' p.2) ^ (k - r))
        (mu1.prod (cubeProb n)) := fun r _ =>
    (integrable_of_continuous_mu1 (continuous_const.mul (continuous_id.pow r))).mul_prod
      (integrable_of_continuous_cubeProb ((continuous_linForm v').pow (k - r)))
  rw [hexp, integral_finset_sum_local (Finset.range (k + 1)) hint_r]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_prod_mul (fun t => (k.choose r : ℝ) * (v 0) ^ r * t ^ r)
      (fun y => (linForm v' y) ^ (k - r))]
  congr 1
  have h1 : (fun t : ℝ => (k.choose r : ℝ) * (v 0) ^ r * t ^ r) =
      (fun t : ℝ => ((k.choose r : ℝ) * (v 0) ^ r) * t ^ r) := by ext t; ring
  rw [h1, integral_const_mul]

private lemma integral_linForm_sq : ∀ {m : ℕ} (v : Space m),
    (∫ x, (linForm v x) ^ 2 ∂(cubeProb m)) = sqNorm v / 3
  | 0, v => by
    have h0 : (fun x : Space 0 => (linForm v x) ^ 2) = fun _ => 0 := by ext x; simp [linForm]
    rw [h0, integral_zero]; simp [sqNorm]
  | n + 1, v => by
    rw [integral_linForm_pow_succ n 2 v, sqNorm_succ]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [show 2 - 0 = 2 from rfl, show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
      show Nat.choose 2 0 = 1 from rfl, show Nat.choose 2 1 = 2 from rfl,
      show Nat.choose 2 2 = 1 from rfl,
      integral_mu1_pow_zero, integral_mu1_pow_one, integral_mu1_pow_two]
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul]
    rw [integral_linForm_sq (fun j => v j.succ)]
    push_cast; ring

private lemma integral_linForm_four : ∀ {m : ℕ} (v : Space m),
    (∫ x, (linForm v x) ^ 4 ∂(cubeProb m)) =
      (sqNorm v) ^ 2 / 3 - (2 / 15 : ℝ) * ∑ j : Fin m, (v j) ^ 4
  | 0, v => by
    have h0 : (fun x : Space 0 => (linForm v x) ^ 4) = fun _ => 0 := by ext x; simp [linForm]
    rw [h0, integral_zero]; simp [sqNorm]
  | n + 1, v => by
    rw [integral_linForm_pow_succ n 4 v, sqNorm_succ,
      Fin.sum_univ_succ (fun j : Fin (n + 1) => (v j) ^ 4)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [show 4 - 0 = 4 from rfl, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
      show 4 - 3 = 1 from rfl, show 4 - 4 = 0 from rfl,
      show Nat.choose 4 0 = 1 from rfl, show Nat.choose 4 1 = 4 from rfl,
      show Nat.choose 4 2 = 6 from rfl, show Nat.choose 4 3 = 4 from rfl,
      show Nat.choose 4 4 = 1 from rfl,
      integral_mu1_pow_zero, integral_mu1_pow_one, integral_mu1_pow_two,
      integral_mu1_pow_three, integral_mu1_pow_four]
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul]
    rw [integral_linForm_sq (fun j => v j.succ), integral_linForm_four (fun j => v j.succ)]
    push_cast; ring

private lemma integral_linForm_four_le {m : ℕ} (v : Space m) :
    (∫ x, (linForm v x) ^ 4 ∂(cubeProb m)) ≤ (sqNorm v) ^ 2 / 3 := by
  rw [integral_linForm_four]
  have hsum : 0 ≤ ∑ j : Fin m, (v j) ^ 4 := Finset.sum_nonneg fun j _ => by positivity
  linarith

private lemma basic_body_bounds {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)}
    (hK : SymmBody K) (hsub : K ⊆ cube n) :
    0 < volFrac K ∧ volFrac K ≤ 1 ∧ 0 ≤ missingFrac K ∧ missingFrac K < 1 ∧
      0 ≤ distCube (unif K) ∧ distCube (unif K) ≤ missingFrac K ∧
      0 ≤ missingTrace K := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hvol_pos : 0 < vol K := hK.vol_pos
  have hvol_le : vol K ≤ (2 : ℝ) ^ n := by
    rw [← Witnesses.vol_cube n]
    exact measureReal_mono hsub (Witnesses.cube_symmBody n).compact.measure_lt_top.ne
  have hp_pos : 0 < volFrac K := div_pos hvol_pos h2pos
  have hp_le : volFrac K ≤ 1 := (div_le_one h2pos).mpr hvol_le
  have ha_nn : 0 ≤ missingFrac K := by unfold missingFrac; linarith
  have ha_lt : missingFrac K < 1 := by unfold missingFrac; linarith
  have htv_nn : ∀ A : Frame n, 0 ≤ tv (unif K) (unif (A '' cube n)) := fun A => by
    unfold tv; exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
  have hd_nn : 0 ≤ distCube (unif K) := by
    unfold distCube
    exact le_ciInf htv_nn
  have htv_cube : tv (unif K) (unif (cube n)) = missingFrac K := by
    rw [tv_unif_overlap hK.toConvexBody (Witnesses.cube_symmBody n).toConvexBody,
      inter_eq_left.mpr hsub, Witnesses.vol_cube, max_eq_right hvol_le, missingFrac, volFrac]
  have hd_le : distCube (unif K) ≤ missingFrac K := by
    unfold distCube
    have hbdd : BddBelow (Set.range fun A : Frame n => tv (unif K) (unif (A '' cube n))) :=
      ⟨0, by rintro _ ⟨A, rfl⟩; exact htv_nn A⟩
    have h1 := ciInf_le hbdd (LinearEquiv.refl ℝ (Space n))
    have himg : (LinearEquiv.refl ℝ (Space n)) '' cube n = cube n := by ext x; simp
    rw [himg, htv_cube] at h1
    exact h1
  have hT_nn : 0 ≤ missingTrace K := by
    obtain ⟨C, hC0, hlc⟩ := ScalarMarginals.cube_logConcave_trace_lower
    let f : Space n → ℝ := K.indicator (fun _ => (1 : ℝ))
    have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
    have hf0 : ∀ x ∈ cube n, 0 ≤ f x := fun x _ => by
      by_cases hx : x ∈ K <;> simp [f, hx]
    have hfm : Measurable f := measurable_const.indicator hKm
    have hflc : ∀ x ∈ cube n, ∀ y ∈ cube n, ∀ t : ℝ, 0 < t → t < 1 →
        f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y) := by
      intro x _ y _ t ht0 ht1
      have ht1' : 0 < 1 - t := sub_pos.mpr ht1
      by_cases hx : x ∈ K
      · by_cases hy : y ∈ K
        · have hxy : (1 - t) • x + t • y ∈ K :=
            hK.convex hx hy ht1'.le ht0.le (sub_add_cancel 1 t)
          simp [f, hx, hy, hxy]
        · simp [f, hx, hy, Real.zero_rpow ht0.ne']
          by_cases hxy : (1 - t) • x + t • y ∈ K <;> simp [hxy]
      · simp [f, hx, Real.zero_rpow ht1'.ne']
        by_cases hxy : (1 - t) • x + t • y ∈ K <;> simp [hxy]
    have hfint : Integrable f (cubeProb n) :=
      Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        by_cases hx : x ∈ K <;> simp [f, hx])
    have hf_int_eq : (∫ x, f x ∂(cubeProb n)) = volFrac K := by
      rw [← integral_mul_unif_cube]
      have hfun : (fun x => f x * unif (cube n) x) = K.indicator (fun _ => ((2 : ℝ) ^ n)⁻¹) := by
        ext x
        by_cases hx : x ∈ K
        · simp [f, hx, unif, hsub hx, Witnesses.vol_cube]
        · simp [f, hx]
      rw [hfun, integral_indicator hKm, setIntegral_const, smul_eq_mul, volFrac, div_eq_mul_inv]
      rfl
    have hf_pos : 0 < ∫ x, f x ∂(cubeProb n) := by rw [hf_int_eq]; exact hp_pos
    have hmean0 : ∀ i : Fin n, (∫ x, x i * f x ∂(cubeProb n)) = 0 := by
      intro i
      have hneg := integral_neg_cubeProb (fun x : Space n => x i * f x)
      have hodd : (fun x : Space n => (-x) i * f (-x)) = fun x => -(x i * f x) := by
        ext x
        have hmem : -x ∈ K ↔ x ∈ K := ⟨fun h => by simpa using hK.symm (-x) h, hK.symm x⟩
        by_cases hx : x ∈ K <;> simp [f, hx, hmem.mpr, mt hmem.mp]
      rw [hodd, integral_neg] at hneg
      linarith
    have hscore_eq : -(∫ x, totalScore x * f x ∂(cubeProb n)) = missingTrace K := by
      have hint_score : ∀ i : Fin n, Integrable (coordScore i) (cubeProb n) := fun i =>
        integrable_of_continuous_cubeProb
          ((continuous_const.mul ((continuous_apply i).pow 2)).sub continuous_const)
      have htot_eq : (fun x => totalScore x * f x) = fun x => ∑ i : Fin n, K.indicator (coordScore i) x := by
        ext x; unfold totalScore
        by_cases hx : x ∈ K <;> simp [f, hx]
      rw [htot_eq, integral_finset_sum_local Finset.univ (fun i _ => (hint_score i).indicator hKm),
        ← Finset.sum_neg_distrib, missingTrace]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcube0 : (∫ x, coordScore i x ∂(cubeProb n)) = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [integral_split i]
        have hfun : (fun p : ℝ × Space k => coordScore i (i.insertNth p.1 p.2)) =
            fun p => (3 * p.1 ^ 2 - 1) * (1 : ℝ) := by
          ext p; simp [coordScore, Fin.insertNth_apply_same]
        rw [hfun, integral_prod_mul (fun t => 3 * t ^ 2 - 1) (fun _ => (1 : ℝ))]
        have h1 : (∫ t : ℝ, (3 * t ^ 2 - 1) ∂mu1) = 0 := by
          have hint3 : Integrable (fun t : ℝ => (3 : ℝ) * t ^ 2) mu1 :=
            integrable_of_continuous_mu1 (by fun_prop)
          rw [integral_sub hint3 (integrable_const (1 : ℝ)), integral_const_mul,
            integral_mu1_pow_two, integral_const, probReal_univ, smul_eq_mul]
          norm_num
        rw [h1, zero_mul]
      have hadd : (∫ x, K.indicator (coordScore i) x ∂(cubeProb n)) +
          (∫ x, Kᶜ.indicator (coordScore i) x ∂(cubeProb n)) =
          ∫ x, coordScore i x ∂(cubeProb n) := by
        rw [← integral_add ((hint_score i).indicator hKm) ((hint_score i).indicator hKm.compl)]
        congr 1; ext x; by_cases hx : x ∈ K <;> simp [hx]
      unfold missingTraceCoord
      linarith
    have hres := hlc n hn f hf0 hfm hflc hfint hf_pos
    simp only [hmean0, zero_pow (by omega : 2 ≠ 0), Finset.sum_const_zero, mul_zero, zero_div] at hres
    linarith
  exact ⟨hp_pos, hp_le, ha_nn, ha_lt, hd_nn, hd_le, hT_nn⟩

/-! ### Section 3: Trapezoid Mixture Identity and Uniform-Mixture Representation -/

private lemma integral_mu1_comp_affine {φ : ℝ → ℝ} (hφ : Continuous φ)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ u, φ (a * u + b) ∂mu1) =
      (2 * a)⁻¹ * ((∫ z in (0 : ℝ)..(a + b), φ z) - ∫ z in (0 : ℝ)..(-a + b), φ z) := by
  let F : ℝ → ℝ := fun y => ∫ z in (0 : ℝ)..y, φ z
  have hF : ∀ y : ℝ, HasDerivAt F (φ y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 y)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
  have hderiv : ∀ u ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t => a⁻¹ * F (a * t + b)) (φ (a * u + b)) u := by
    intro u _
    have hlin : HasDerivAt (fun t => a * t + b) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).add_const b
    have hcomp : HasDerivAt (fun t => F (a * t + b)) (φ (a * u + b) * a) u := by
      simpa [Function.comp_def] using (hF (a * u + b)).comp u hlin
    convert hcomp.const_mul a⁻¹ using 1
    field_simp [ha.ne']
  rw [integral_mu1]
  have hint : IntervalIntegrable (fun u => φ (a * u + b)) volume (-1) 1 :=
    (hφ.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have h1 : a * (1 : ℝ) + b = a + b := by ring
  have h2 : a * (-1 : ℝ) + b = -a + b := by ring
  rw [h1, h2]
  field_simp [ha.ne']

private lemma trapezoid_mixture_identity (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    (∫ t, (∫ u, φ (a * u + b * t) ∂mu1) ∂mu1) =
      ∫ s, (∫ u, φ (Real.sqrt (a ^ 2 + b ^ 2 + 2 * a * b * s) * u) ∂mu1) ∂mu1 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, mul_zero, zero_add, zero_pow (by omega : 2 ≠ 0), add_zero, Real.sqrt_sq hb]
    have h1 : (fun t : ℝ => ∫ u, φ (b * t) ∂mu1) = fun t => φ (b * t) := by
      ext t; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [h1, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [zero_mul, mul_zero, add_zero, zero_pow (by omega : 2 ≠ 0), Real.sqrt_sq ha_pos.le,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  let F : ℝ → ℝ := fun y => ∫ z in (0 : ℝ)..y, φ z
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (φ y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 y)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y => (hF_deriv y).continuousAt
  let G : ℝ → ℝ := fun y => ∫ z in (0 : ℝ)..y, F z
  have hG_deriv : ∀ y : ℝ, HasDerivAt G (F y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 y)
      (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun y => (hG_deriv y).continuousAt
  have hlhs : (∫ t, (∫ u, φ (a * u + b * t) ∂mu1) ∂mu1) =
      (4 * a * b)⁻¹ * (G (a + b) + G (-(a + b)) - G (a - b) - G (-(a - b))) := by
    have hinner : (fun t : ℝ => ∫ u, φ (a * u + b * t) ∂mu1) =
        fun t => (2 * a)⁻¹ * (F (a + b * t) - F (-a + b * t)) := by
      ext t; exact integral_mu1_comp_affine hφ ha_pos (b * t)
    rw [hinner, integral_mu1]
    have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s => (2 * a * b)⁻¹ * (G (a + b * s) - G (-a + b * s)))
          ((2 * a)⁻¹ * (F (a + b * t) - F (-a + b * t))) t := by
      intro t _
      have hl1 : HasDerivAt (fun s => a + b * s) b t := by
        simpa using ((hasDerivAt_id t).const_mul b).const_add a
      have hl2 : HasDerivAt (fun s => -a + b * s) b t := by
        simpa using ((hasDerivAt_id t).const_mul b).const_add (-a)
      have hc1 : HasDerivAt (fun s => G (a + b * s)) (F (a + b * t) * b) t := by
        simpa [Function.comp_def] using (hG_deriv (a + b * t)).comp t hl1
      have hc2 : HasDerivAt (fun s => G (-a + b * s)) (F (-a + b * t) * b) t := by
        simpa [Function.comp_def] using (hG_deriv (-a + b * t)).comp t hl2
      have hsub : HasDerivAt (fun s => G (a + b * s) - G (-a + b * s))
          (F (a + b * t) * b - F (-a + b * t) * b) t := hc1.sub hc2
      convert hsub.const_mul (2 * a * b)⁻¹ using 1
      field_simp [ha_pos.ne', hb_pos.ne']
    have hint : IntervalIntegrable (fun t => (2 * a)⁻¹ * (F (a + b * t) - F (-a + b * t)))
        volume (-1) 1 :=
      (continuous_const.mul ((hF_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
        (hF_cont.comp (continuous_const.add (continuous_const.mul continuous_id))))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : a + b * (1 : ℝ) = a + b := by ring
    have h2 : -a + b * (1 : ℝ) = -(a - b) := by ring
    have h3 : a + b * (-1 : ℝ) = a - b := by ring
    have h4 : -a + b * (-1 : ℝ) = -(a + b) := by ring
    rw [h1, h2, h3, h4]
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  let r : ℝ → ℝ := fun s => Real.sqrt (a ^ 2 + b ^ 2 + 2 * a * b * s)
  let g : ℝ → ℝ := fun s => ∫ u, φ (r s * u) ∂mu1
  have hr_cont : Continuous r := by unfold r; fun_prop
  have hg_cont : Continuous g := by
    have hcont2 : Continuous (fun p : ℝ × ℝ => φ (r p.1 * p.2)) :=
      hφ.comp ((hr_cont.comp continuous_fst).mul continuous_snd)
    rw [continuous_iff_continuousAt]
    intro s₀
    have hcomp : g = fun s => (2 : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1, φ (r s * u) := by
      ext s; exact integral_mu1 (fun u => φ (r s * u))
    rw [hcomp]
    have hint_cont : ContinuousAt (fun s => ∫ u in (-1 : ℝ)..1, φ (r s * u)) s₀ := by
      have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun s u => φ (r s * u)) hcont2 (-1 : ℝ) 1
      exact h.continuousAt
    exact continuousAt_const.mul hint_cont
  let H : ℝ → ℝ := fun s => G (r s) + G (-r s)
  have hH_cont : Continuous H := (hG_cont.comp hr_cont).add (hG_cont.comp hr_cont.neg)
  have heps : ∀ ε : ℝ, 0 < ε → ε < 2 →
      (2 : ℝ)⁻¹ * (∫ s in (-1 + ε)..(1 : ℝ), g s) =
        (4 * a * b)⁻¹ * (H 1 - H (-1 + ε)) := by
    intro ε hε0 hε2
    have hle : -1 + ε ≤ 1 := by linarith
    have hr_pos : ∀ s ∈ uIcc (-1 + ε) (1 : ℝ), 0 < a ^ 2 + b ^ 2 + 2 * a * b * s := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      have h1 : 2 * a * b * (-1 + ε) ≤ 2 * a * b * s :=
        mul_le_mul_of_nonneg_left hs.1 (by positivity)
      nlinarith [sq_nonneg (a - b), mul_pos ha_pos hb_pos]
    have hderiv : ∀ s ∈ uIcc (-1 + ε) (1 : ℝ),
        HasDerivAt (fun t => (2 * a * b)⁻¹ * H t) (g s) s := by
      intro s hs
      have hrad : 0 < a ^ 2 + b ^ 2 + 2 * a * b * s := hr_pos s hs
      have hrs_pos : 0 < r s := Real.sqrt_pos.mpr hrad
      have hr_d : HasDerivAt r (a * b / r s) s := by
        have hl : HasDerivAt (fun t => a ^ 2 + b ^ 2 + 2 * a * b * t) (2 * a * b) s := by
          simpa using ((hasDerivAt_id s).const_mul (2 * a * b)).const_add (a ^ 2 + b ^ 2)
        have hsq : HasDerivAt r (2 * a * b / (2 * r s)) s := hl.sqrt hrad.ne'
        convert hsq using 1
        field_simp [hrs_pos.ne']
      have hH_d : HasDerivAt H ((F (r s) - F (-r s)) * (a * b / r s)) s := by
        have hd1 : HasDerivAt (fun t => G (r t)) (F (r s) * (a * b / r s)) s := by
          simpa [Function.comp_def] using (hG_deriv (r s)).comp s hr_d
        have hd2 : HasDerivAt (fun t => G (-r t)) (F (-r s) * (-(a * b / r s))) s := by
          simpa [Function.comp_def] using (hG_deriv (-r s)).comp s hr_d.neg
        have hadd : HasDerivAt H (F (r s) * (a * b / r s) + F (-r s) * -(a * b / r s)) s :=
          hd1.add hd2
        convert hadd using 1; ring
      have hg_eq : g s = (2 * r s)⁻¹ * (F (r s) - F (-r s)) := by
        have h := integral_mu1_comp_affine hφ hrs_pos 0
        simpa [g, F] using h
      rw [hg_eq]
      convert hH_d.const_mul (2 * a * b)⁻¹ using 1
      field_simp [ha_pos.ne', hb_pos.ne', hrs_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  have hrhs : (∫ s, g s ∂mu1) = (4 * a * b)⁻¹ * (H 1 - H (-1)) := by
    rw [integral_mu1]
    let seq : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 2)
    have hseq_pos : ∀ k, 0 < seq k := fun k => by positivity
    have hseq_lt : ∀ k, seq k < 2 := fun k => by
      dsimp only [seq]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hseq_tend : Tendsto seq atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq, one_div] using h1
    have hpt_tend : Tendsto (fun k => -1 + seq k) atTop (𝓝 (-1 : ℝ)) := by
      simpa using tendsto_const_nhds.add hseq_tend
    have hlhs_tend : Tendsto (fun k => (2 : ℝ)⁻¹ * ∫ s in (-1 + seq k)..(1 : ℝ), g s)
        atTop (𝓝 ((2 : ℝ)⁻¹ * ∫ s in (-1 : ℝ)..1, g s)) := by
      have hcont_int : Continuous (fun x => ∫ s in x..(1 : ℝ), g s) := by
        have h1 : (fun x => ∫ s in x..(1 : ℝ), g s) =
            fun x => (∫ s in (0 : ℝ)..1, g s) - ∫ s in (0 : ℝ)..x, g s := by
          ext x
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable (μ := volume) 0 x)
            (hg_cont.intervalIntegrable (μ := volume) x 1)
          linarith
        rw [h1]
        refine continuous_const.sub (continuous_iff_continuousAt.mpr fun x => ?_)
        exact (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (μ := volume) 0 x)
          (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).continuousAt
      exact (tendsto_const_nhds.mul (hcont_int.continuousAt.tendsto.comp hpt_tend))
    have hrhs_tend : Tendsto (fun k => (4 * a * b)⁻¹ * (H 1 - H (-1 + seq k)))
        atTop (𝓝 ((4 * a * b)⁻¹ * (H 1 - H (-1)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (hH_cont.continuousAt.tendsto.comp hpt_tend))
    have heq_seq : (fun k => (2 : ℝ)⁻¹ * ∫ s in (-1 + seq k)..(1 : ℝ), g s) =
        fun k => (4 * a * b)⁻¹ * (H 1 - H (-1 + seq k)) :=
      funext fun k => heps (seq k) (hseq_pos k) (hseq_lt k)
    rw [heq_seq] at hlhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  have hH1 : H 1 = G (a + b) + G (-(a + b)) := by
    have hr1 : r 1 = a + b := by
      dsimp only [r]
      have : a ^ 2 + b ^ 2 + 2 * a * b * 1 = (a + b) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]
    simp [H, hr1]
  have hHm1 : H (-1) = G (a - b) + G (-(a - b)) := by
    have hrm1 : r (-1) = |a - b| := by
      dsimp only [r]
      have : a ^ 2 + b ^ 2 + 2 * a * b * (-1) = (a - b) ^ 2 := by ring
      rw [this, Real.sqrt_sq_eq_abs]
    simp only [H, hrm1]
    rcases le_total b a with hba | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_neg, add_comm]
  rw [hlhs, hrhs, hH1, hHm1]
  ring

private def mixRad : ∀ {m : ℕ}, Space m → Space m → ℝ
  | 0, _, _ => 0
  | _ + 1, v, w =>
      Real.sqrt ((v 0) ^ 2 + (mixRad (fun j => v j.succ) (fun j => w j.succ)) ^ 2 +
        2 * |v 0| * mixRad (fun j => v j.succ) (fun j => w j.succ) * w 0)

private lemma mixRad_nonneg : ∀ {m : ℕ} (v w : Space m), 0 ≤ mixRad v w
  | 0, _, _ => le_rfl
  | _ + 1, _, _ => Real.sqrt_nonneg _

private lemma continuous_mixRad : ∀ {m : ℕ} (v : Space m), Continuous (mixRad v)
  | 0, _ => continuous_const
  | _ + 1, v => by
    have ih := continuous_mixRad (fun j => v j.succ)
    have hcomp : Continuous (fun w : Space (_ + 1) => mixRad (fun j => v j.succ) (fun j => w j.succ)) :=
      ih.comp (continuous_pi fun j => continuous_apply j.succ)
    have hfun : mixRad v = fun w =>
        Real.sqrt ((v 0) ^ 2 + (mixRad (fun j => v j.succ) (fun j => w j.succ)) ^ 2 +
          2 * |v 0| * mixRad (fun j => v j.succ) (fun j => w j.succ) * w 0) := rfl
    rw [hfun]
    fun_prop

private lemma mixRad_insertNth_zero {n : ℕ} (v : Space (n + 1)) (s : ℝ) (w' : Space n) :
    mixRad v ((0 : Fin (n + 1)).insertNth s w') =
      Real.sqrt ((v 0) ^ 2 + (mixRad (fun j => v j.succ) w') ^ 2 +
        2 * |v 0| * mixRad (fun j => v j.succ) w' * s) := by
  simp only [mixRad, Fin.insertNth_apply_same]
  have hsucc : (fun j : Fin n => ((0 : Fin (n + 1)).insertNth s w' : Space (n + 1)) j.succ) = w' := by
    ext j; rfl
  rw [hsucc]

private lemma mixRad_sq_insertNth_zero {n : ℕ} (v : Space (n + 1)) {s : ℝ} (hs : |s| ≤ 1)
    (w' : Space n) :
    (mixRad v ((0 : Fin (n + 1)).insertNth s w')) ^ 2 =
      (v 0) ^ 2 + (mixRad (fun j => v j.succ) w') ^ 2 +
        2 * |v 0| * mixRad (fun j => v j.succ) w' * s := by
  rw [mixRad_insertNth_zero, Real.sq_sqrt]
  have h1 : -1 ≤ s := (abs_le.mp hs).1
  have hr : 0 ≤ mixRad (fun j => v j.succ) w' := mixRad_nonneg _ _
  have habs : |v 0| ^ 2 = (v 0) ^ 2 := sq_abs (v 0)
  nlinarith [sq_nonneg (|v 0| - mixRad (fun j => v j.succ) w'), mul_nonneg (abs_nonneg (v 0)) hr]

private lemma integral_mixRad_sq : ∀ {m : ℕ} (v : Space m),
    (∫ w, (mixRad v w) ^ 2 ∂(cubeProb m)) = sqNorm v
  | 0, v => by simp [mixRad, sqNorm]
  | n + 1, v => by
    let v' : Space n := fun j => v j.succ
    rw [integral_split (0 : Fin (n + 1)), sqNorm_succ]
    have hcont : Continuous (fun p : ℝ × Space n => (mixRad v ((0 : Fin (n + 1)).insertNth p.1 p.2)) ^ 2) :=
      ((continuous_mixRad v).pow 2).comp
        ((continuous_pi fun j => by
          refine Fin.cases continuous_fst (fun k => (continuous_apply k).comp continuous_snd) j))
    have hint : Integrable (fun p : ℝ × Space n => (mixRad v ((0 : Fin (n + 1)).insertNth p.1 p.2)) ^ 2)
        (mu1.prod (cubeProb n)) := by
      have h1 : Integrable (fun x => (mixRad v x) ^ 2) (cubeProb (n + 1)) :=
        integrable_of_continuous_cubeProb ((continuous_mixRad v).pow 2)
      have h2 := (measurePreserving_split (0 : Fin (n + 1))).symm.integrable_comp_of_integrable h1
      simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk] using h2
    rw [integral_prod_symm _ hint]
    have hinner : ∀ w' : Space n,
        (∫ s : ℝ, (mixRad v ((0 : Fin (n + 1)).insertNth s w')) ^ 2 ∂mu1) =
          (v 0) ^ 2 + (mixRad v' w') ^ 2 := by
      intro w'
      have hae : (fun s : ℝ => (mixRad v ((0 : Fin (n + 1)).insertNth s w')) ^ 2) =ᵐ[mu1]
          fun s : ℝ => ((v 0) ^ 2 + (mixRad v' w') ^ 2) + (2 * |v 0| * mixRad v' w') * s := by
        filter_upwards [ae_mu1_mem] with s hs
        rw [mixRad_sq_insertNth_zero v (abs_le.mpr hs) w']
      have hi1 : Integrable (fun _ : ℝ => (v 0) ^ 2 + (mixRad v' w') ^ 2) mu1 := integrable_const _
      have hi2 : Integrable (fun s : ℝ => (2 * |v 0| * mixRad v' w') * s) mu1 :=
        integrable_of_continuous_mu1 (by fun_prop)
      rw [integral_congr_ae hae, integral_add hi1 hi2,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      have h1 : (∫ s : ℝ, s ∂mu1) = 0 := by simpa using integral_mu1_pow_one
      rw [h1, mul_zero, add_zero]
    simp_rw [hinner]
    have hj1 : Integrable (fun _ : Space n => (v 0) ^ 2) (cubeProb n) := integrable_const _
    have hj2 : Integrable (fun w' : Space n => (mixRad v' w') ^ 2) (cubeProb n) :=
      integrable_of_continuous_cubeProb ((continuous_mixRad v').pow 2)
    rw [integral_add hj1 hj2,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_mixRad_sq v']

private lemma integral_mixRad_four_le : ∀ {m : ℕ} (v : Space m),
    (∫ w, (mixRad v w) ^ 4 ∂(cubeProb m)) ≤ 2 * (sqNorm v) ^ 2
  | 0, v => by simp [mixRad, sqNorm]
  | n + 1, v => by
    let v' : Space n := fun j => v j.succ
    rw [integral_split (0 : Fin (n + 1)), sqNorm_succ]
    have hint : Integrable (fun p : ℝ × Space n => (mixRad v ((0 : Fin (n + 1)).insertNth p.1 p.2)) ^ 4)
        (mu1.prod (cubeProb n)) := by
      have h1 : Integrable (fun x => (mixRad v x) ^ 4) (cubeProb (n + 1)) :=
        integrable_of_continuous_cubeProb ((continuous_mixRad v).pow 4)
      have h2 := (measurePreserving_split (0 : Fin (n + 1))).symm.integrable_comp_of_integrable h1
      simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk] using h2
    rw [integral_prod_symm _ hint]
    have hinner : ∀ w' : Space n,
        (∫ s : ℝ, (mixRad v ((0 : Fin (n + 1)).insertNth s w')) ^ 4 ∂mu1) =
          (v 0) ^ 4 + (10 / 3 : ℝ) * (v 0) ^ 2 * (mixRad v' w') ^ 2 + (mixRad v' w') ^ 4 := by
      intro w'
      have hae : (fun s : ℝ => (mixRad v ((0 : Fin (n + 1)).insertNth s w')) ^ 4) =ᵐ[mu1]
          fun s : ℝ => (((v 0) ^ 2 + (mixRad v' w') ^ 2) ^ 2 +
            (4 * |v 0| * mixRad v' w' * ((v 0) ^ 2 + (mixRad v' w') ^ 2)) * s) +
            (4 * (v 0) ^ 2 * (mixRad v' w') ^ 2) * s ^ 2 := by
        filter_upwards [ae_mu1_mem] with s hs
        have hsq := mixRad_sq_insertNth_zero v (abs_le.mpr hs) w'
        have hpow4 : (mixRad v ((0 : Fin (n + 1)).insertNth s w')) ^ 4 =
            ((mixRad v ((0 : Fin (n + 1)).insertNth s w')) ^ 2) ^ 2 := by ring
        rw [hpow4, hsq]
        have habs : |v 0| ^ 2 = (v 0) ^ 2 := sq_abs (v 0)
        calc ((v 0) ^ 2 + (mixRad v' w') ^ 2 + 2 * |v 0| * mixRad v' w' * s) ^ 2
            = ((v 0) ^ 2 + (mixRad v' w') ^ 2) ^ 2 +
                4 * |v 0| * mixRad v' w' * ((v 0) ^ 2 + (mixRad v' w') ^ 2) * s +
                4 * |v 0| ^ 2 * (mixRad v' w') ^ 2 * s ^ 2 := by ring
          _ = (((v 0) ^ 2 + (mixRad v' w') ^ 2) ^ 2 +
                (4 * |v 0| * mixRad v' w' * ((v 0) ^ 2 + (mixRad v' w') ^ 2)) * s) +
                (4 * (v 0) ^ 2 * (mixRad v' w') ^ 2) * s ^ 2 := by rw [habs]
      rw [integral_congr_ae hae]
      have h1 : Integrable (fun _ : ℝ => ((v 0) ^ 2 + (mixRad v' w') ^ 2) ^ 2) mu1 := integrable_const _
      have h2 : Integrable (fun s : ℝ => (4 * |v 0| * mixRad v' w' * ((v 0) ^ 2 + (mixRad v' w') ^ 2)) * s) mu1 :=
        integrable_of_continuous_mu1 (by fun_prop)
      have h12 : Integrable (fun s : ℝ => ((v 0) ^ 2 + (mixRad v' w') ^ 2) ^ 2 +
          (4 * |v 0| * mixRad v' w' * ((v 0) ^ 2 + (mixRad v' w') ^ 2)) * s) mu1 := h1.add h2
      have h3 : Integrable (fun s : ℝ => (4 * (v 0) ^ 2 * (mixRad v' w') ^ 2) * s ^ 2) mu1 :=
        integrable_of_continuous_mu1 (by fun_prop)
      rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ,
        smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
        show (∫ s : ℝ, s ∂mu1) = 0 by simpa using integral_mu1_pow_one,
        integral_mu1_pow_two]
      ring
    simp_rw [hinner]
    have hi1 : Integrable (fun _ : Space n => (v 0) ^ 4) (cubeProb n) := integrable_const _
    have hi2 : Integrable (fun w' : Space n => (10 / 3 : ℝ) * (v 0) ^ 2 * (mixRad v' w') ^ 2) (cubeProb n) :=
      integrable_of_continuous_cubeProb (by have := continuous_mixRad v'; fun_prop)
    have hi12 : Integrable (fun w' : Space n => (v 0) ^ 4 + (10 / 3 : ℝ) * (v 0) ^ 2 * (mixRad v' w') ^ 2)
        (cubeProb n) := hi1.add hi2
    have hi3 : Integrable (fun w' : Space n => (mixRad v' w') ^ 4) (cubeProb n) :=
      integrable_of_continuous_cubeProb ((continuous_mixRad v').pow 4)
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, integral_mixRad_sq v']
    have h4 := integral_mixRad_four_le v'
    have hsq0 : 0 ≤ sqNorm v' := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (v 0)]

private lemma integral_linForm_eq_mixRad : ∀ {m : ℕ} (v : Space m) (φ : ℝ → ℝ), Continuous φ →
    (∫ x, φ (linForm v x) ∂(cubeProb m)) =
      ∫ w, (∫ u, φ (mixRad v w * u) ∂mu1) ∂(cubeProb m)
  | 0, v, φ, _ => by
    have h1 : (fun x : Space 0 => φ (linForm v x)) = fun _ => φ 0 := by ext x; simp [linForm]
    have h2 : (fun w : Space 0 => ∫ u, φ (mixRad v w * u) ∂mu1) = fun _ => φ 0 := by
      ext w; simp [mixRad]
    rw [h1, h2]
  | n + 1, v, φ, hφ => by
    let v' : Space n := fun j => v j.succ
    rw [integral_split (0 : Fin (n + 1))]
    have hint1 : Integrable (fun p : ℝ × Space n => φ (linForm v ((0 : Fin (n + 1)).insertNth p.1 p.2)))
        (mu1.prod (cubeProb n)) := by
      have h1 : Integrable (fun x => φ (linForm v x)) (cubeProb (n + 1)) :=
        integrable_of_continuous_cubeProb (hφ.comp (continuous_linForm v))
      have h2 := (measurePreserving_split (0 : Fin (n + 1))).symm.integrable_comp_of_integrable h1
      simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk] using h2
    rw [integral_prod _ hint1]
    have hstep1 : ∀ t : ℝ,
        (∫ y : Space n, φ (linForm v ((0 : Fin (n + 1)).insertNth t y)) ∂(cubeProb n)) =
          ∫ w' : Space n, (∫ u : ℝ, φ (mixRad v' w' * u + v 0 * t) ∂mu1) ∂(cubeProb n) := by
      intro t
      have hrew : (fun y : Space n => φ (linForm v ((0 : Fin (n + 1)).insertNth t y))) =
          fun y => φ (linForm v' y + v 0 * t) := by
        ext y; rw [linForm_insertNth_zero]; congr 1; dsimp only [v']; ring
      rw [hrew]
      exact integral_linForm_eq_mixRad v' (fun z => φ (z + v 0 * t))
        (hφ.comp (continuous_id.add continuous_const))
    simp_rw [hstep1]
    let Ψ : ℝ × Space n → ℝ := fun p => ∫ u : ℝ, φ (mixRad v' p.2 * u + v 0 * p.1) ∂mu1
    have hΨ_cont : Continuous Ψ := by
      have hcont3 : Continuous (fun q : (ℝ × Space n) × ℝ => φ (mixRad v' q.1.2 * q.2 + v 0 * q.1.1)) :=
        hφ.comp ((((continuous_mixRad v').comp (continuous_snd.comp continuous_fst)).mul continuous_snd).add
          (continuous_const.mul (continuous_fst.comp continuous_fst)))
      have h1 : Ψ = fun p => (2 : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1, φ (mixRad v' p.2 * u + v 0 * p.1) := by
        ext p; exact integral_mu1 _
      rw [h1]
      exact continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℝ × Space n) u => φ (mixRad v' p.2 * u + v 0 * p.1)) hcont3 (-1 : ℝ) 1)
    have hΨ_int : Integrable Ψ (mu1.prod (cubeProb n)) := by
      have hcomp : IsCompact (Icc (-1 : ℝ) 1 ×ˢ cube n) :=
        isCompact_Icc.prod (Witnesses.cube_symmBody n).compact
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hΨ_cont.continuousOn
      have hae : ∀ᵐ p ∂(mu1.prod (cubeProb n)), p ∈ Icc (-1 : ℝ) 1 ×ˢ cube n :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_cube n))).mpr
          (ae_mu1_mem.mono fun s hs => (ae_cubeProb_mem n).mono fun w' hw' => ⟨hs, hw'⟩)
      exact Integrable.of_bound hΨ_cont.aestronglyMeasurable C (hae.mono fun p hp => hC p hp)
    rw [show (∫ t : ℝ, (∫ w' : Space n, (∫ u : ℝ, φ (mixRad v' w' * u + v 0 * t) ∂mu1) ∂(cubeProb n)) ∂mu1) =
        ∫ p : ℝ × Space n, Ψ p ∂(mu1.prod (cubeProb n)) from (integral_prod Ψ hΨ_int).symm,
      integral_prod_symm Ψ hΨ_int]
    have hstep2 : ∀ w' : Space n,
        (∫ t : ℝ, Ψ (t, w') ∂mu1) =
          ∫ s : ℝ, (∫ u : ℝ, φ (mixRad v ((0 : Fin (n + 1)).insertNth s w') * u) ∂mu1) ∂mu1 := by
      intro w'
      have hsign : (∫ t : ℝ, (∫ u : ℝ, φ (mixRad v' w' * u + v 0 * t) ∂mu1) ∂mu1) =
          ∫ t : ℝ, (∫ u : ℝ, φ (mixRad v' w' * u + |v 0| * t) ∂mu1) ∂mu1 := by
        rcases le_or_gt 0 (v 0) with hv0 | hv0
        · rw [abs_of_nonneg hv0]
        · rw [abs_of_neg hv0, ← integral_mu1_neg (fun t => ∫ u, φ (mixRad v' w' * u + v 0 * t) ∂mu1)]
          congr 1; ext t; congr 1; ext u; ring_nf
      dsimp only [Ψ]
      rw [hsign, trapezoid_mixture_identity (mixRad v' w') |v 0| (mixRad_nonneg v' w') (abs_nonneg _) φ hφ]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [mixRad_insertNth_zero]
      have habs : |v 0| ^ 2 = (v 0) ^ 2 := sq_abs (v 0)
      have heq : (mixRad v' w') ^ 2 + |v 0| ^ 2 + 2 * mixRad v' w' * |v 0| * s =
          (v 0) ^ 2 + (mixRad v' w') ^ 2 + 2 * |v 0| * mixRad v' w' * s := by rw [habs]; ring
      rw [heq]
    simp_rw [hstep2]
    symm
    rw [integral_split (0 : Fin (n + 1))]
    let Φ : Space (n + 1) → ℝ := fun w => ∫ u : ℝ, φ (mixRad v w * u) ∂mu1
    have hΦ_cont : Continuous Φ := by
      have hcont2 : Continuous (fun q : Space (n + 1) × ℝ => φ (mixRad v q.1 * q.2)) :=
        hφ.comp (((continuous_mixRad v).comp continuous_fst).mul continuous_snd)
      have h1 : Φ = fun w => (2 : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1, φ (mixRad v w * u) := by
        ext w; exact integral_mu1 _
      rw [h1]
      exact continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : Space (n + 1)) u => φ (mixRad v w * u)) hcont2 (-1 : ℝ) 1)
    have hΦ_int : Integrable (fun p : ℝ × Space n => Φ ((0 : Fin (n + 1)).insertNth p.1 p.2))
        (mu1.prod (cubeProb n)) := by
      have h1 : Integrable Φ (cubeProb (n + 1)) := integrable_of_continuous_cubeProb hΦ_cont
      have h2 := (measurePreserving_split (0 : Fin (n + 1))).symm.integrable_comp_of_integrable h1
      simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk] using h2
    exact integral_prod_symm _ hΦ_int

private lemma integral_mu1_excess {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    2 * (∫ u : ℝ, max (0 : ℝ) (|r * u| - t) ∂mu1) = (max 0 (r - t)) ^ 2 / r := by
  rw [integral_mu1]
  have h2 : 2 * ((2 : ℝ)⁻¹ * ∫ u in (-1 : ℝ)..1, max (0 : ℝ) (|r * u| - t)) =
      ∫ u in (-1 : ℝ)..1, max (0 : ℝ) (|r * u| - t) := by ring
  rw [h2]
  rcases le_or_gt r t with hrt | htr
  · rw [max_eq_left (by linarith), zero_pow (by omega : 2 ≠ 0), zero_div]
    have hzero : ∀ u ∈ uIcc (-1 : ℝ) 1, max (0 : ℝ) (|r * u| - t) = 0 := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have habs : |u| ≤ 1 := abs_le.mpr hu
      rw [abs_mul, abs_of_nonneg hr]
      have : r * |u| ≤ r := mul_le_of_le_one_right hr habs
      exact max_eq_left (by linarith)
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  · have hr_pos : 0 < r := lt_of_le_of_lt ht htr
    rw [max_eq_right (by linarith)]
    set c : ℝ := t / r
    have hc0 : 0 ≤ c := div_nonneg ht hr_pos.le
    have hc1 : c < 1 := (div_lt_one hr_pos).mpr htr
    have hcont : Continuous (fun u : ℝ => max (0 : ℝ) (|r * u| - t)) := by fun_prop
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1) (-c))
      (hcont.intervalIntegrable (μ := volume) (-c) c)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1) c)
      (hcont.intervalIntegrable (μ := volume) c 1)
    rw [← hsplit2, ← hsplit1]
    have hmid : (∫ u in (-c)..c, max (0 : ℝ) (|r * u| - t)) = 0 := by
      have hz : ∀ u ∈ uIcc (-c) c, max (0 : ℝ) (|r * u| - t) = 0 := by
        intro u hu
        rw [Set.uIcc_of_le (by linarith)] at hu
        have habs : |u| ≤ c := abs_le.mpr hu
        rw [abs_mul, abs_of_nonneg hr]
        have : r * |u| ≤ t := by
          calc r * |u| ≤ r * (t / r) := mul_le_mul_of_nonneg_left habs hr
            _ = t := mul_div_cancel₀ t hr_pos.ne'
        exact max_eq_left (by linarith)
      rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
    have hright : (∫ u in c..1, max (0 : ℝ) (|r * u| - t)) = (r - t) ^ 2 / (2 * r) := by
      have hcongr : ∀ u ∈ uIcc c 1, max (0 : ℝ) (|r * u| - t) = r * u - t := by
        intro u hu
        rw [Set.uIcc_of_le hc1.le] at hu
        have hu0 : 0 ≤ u := le_trans hc0 hu.1
        rw [abs_of_nonneg (mul_nonneg hr hu0)]
        have hge : t ≤ r * u := by
          calc t = r * c := (mul_div_cancel₀ t hr_pos.ne').symm
            _ ≤ r * u := mul_le_mul_of_nonneg_left hu.1 hr
        exact max_eq_right (by linarith)
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_sub
          ((show Continuous (fun u : ℝ => r * u) by fun_prop).intervalIntegrable (μ := volume) c 1)
          (continuous_const.intervalIntegrable (μ := volume) c 1),
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [c]
      field_simp [hr_pos.ne']
      ring
    have hleft : (∫ u in (-1)..(-c), max (0 : ℝ) (|r * u| - t)) = (r - t) ^ 2 / (2 * r) := by
      have hneg := intervalIntegral.integral_comp_neg (f := fun u => max (0 : ℝ) (|r * u| - t))
        (a := c) (b := 1)
      have heven : (fun u : ℝ => max (0 : ℝ) (|r * (-u)| - t)) =
          fun u => max (0 : ℝ) (|r * u| - t) := by
        ext u; simp [mul_neg, abs_neg]
      rw [heven, hright] at hneg
      simpa using hneg.symm
    rw [hleft, hmid, hright]
    ring

private lemma shear_excess_lower {m : ℕ} (v : Space m) {t : ℝ} (ht : 0 ≤ t)
    (hlt : t < Real.sqrt (sqNorm v)) :
    (Real.sqrt (sqNorm v) - t) ^ 2 ≤
      10 * Real.sqrt (sqNorm v) * ∫ x, max (0 : ℝ) (|linForm v x| - t) ∂(cubeProb m) := by
  set σ : ℝ := Real.sqrt (sqNorm v)
  have hsq_nn : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hσ_pos : 0 < σ := lt_of_le_of_lt ht hlt
  have hσ_sq : σ ^ 2 = sqNorm v := Real.sq_sqrt hsq_nn
  let R : Space m → ℝ := mixRad v
  have hR_nn : ∀ w, 0 ≤ R w := mixRad_nonneg v
  have hR_cont : Continuous R := continuous_mixRad v
  have hR2 : (∫ w, (R w) ^ 2 ∂(cubeProb m)) = σ ^ 2 := by rw [hσ_sq]; exact integral_mixRad_sq v
  have hR4 : (∫ w, (R w) ^ 4 ∂(cubeProb m)) ≤ 2 * σ ^ 4 := by
    have h := integral_mixRad_four_le v
    rw [← hσ_sq] at h
    calc (∫ w, (R w) ^ 4 ∂(cubeProb m)) ≤ 2 * (σ ^ 2) ^ 2 := h
      _ = 2 * σ ^ 4 := by ring
  have hexcess_eq : 2 * (∫ x, max (0 : ℝ) (|linForm v x| - t) ∂(cubeProb m)) =
      ∫ w, (max 0 (R w - t)) ^ 2 / R w ∂(cubeProb m) := by
    have hφ : Continuous (fun y : ℝ => max (0 : ℝ) (|y| - t)) := by fun_prop
    rw [integral_linForm_eq_mixRad v _ hφ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    exact integral_mu1_excess (hR_nn w) ht
  let f : Space m → ℝ := fun w => max 0 (R w - t) / Real.sqrt (R w)
  let g : Space m → ℝ := fun w => Real.sqrt (R w) * (R w + t)
  have hf_sq : ∀ w, (f w) ^ 2 = (max 0 (R w - t)) ^ 2 / R w := by
    intro w
    dsimp only [f]
    rw [div_pow, Real.sq_sqrt (hR_nn w)]
  have hg_sq : ∀ w, (g w) ^ 2 = R w * (R w + t) ^ 2 := by
    intro w
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (hR_nn w)]
  have hfg : ∀ w, f w * g w = max 0 (R w - t) * (R w + t) := by
    intro w
    dsimp only [f, g]
    rcases eq_or_lt_of_le (hR_nn w) with h0 | hpos
    · rw [← h0, Real.sqrt_zero, div_zero, zero_mul, zero_sub, max_eq_left (by linarith), zero_mul]
    · have hs : Real.sqrt (R w) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hs]
  have hf_int : Integrable (fun w => (f w) ^ 2) (cubeProb m) := by
    have hmeas : Measurable (fun w => (max 0 (R w - t)) ^ 2 / R w) :=
      (((continuous_const.max (hR_cont.sub continuous_const)).pow 2).measurable).div hR_cont.measurable
    have hdom : Integrable (fun w => R w) (cubeProb m) := integrable_of_continuous_cubeProb hR_cont
    refine Integrable.mono' hdom ?_ (Eventually.of_forall fun w => ?_)
    · simpa only [hf_sq] using hmeas.aestronglyMeasurable
    · rw [hf_sq, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hR_nn w))]
      rcases eq_or_lt_of_le (hR_nn w) with h0 | hpos
      · rw [← h0, div_zero]
      · rw [div_le_iff₀ hpos]
        have hmax : max 0 (R w - t) ≤ R w := max_le (hR_nn w) (by linarith)
        have hmax0 : 0 ≤ max 0 (R w - t) := le_max_left _ _
        nlinarith
  have hg_int : Integrable (fun w => (g w) ^ 2) (cubeProb m) := by
    simp_rw [hg_sq]
    exact integrable_of_continuous_cubeProb (hR_cont.mul ((hR_cont.add continuous_const).pow 2))
  have hfg_int : Integrable (fun w => f w * g w) (cubeProb m) := by
    simp_rw [hfg]
    exact integrable_of_continuous_cubeProb
      ((continuous_const.max (hR_cont.sub continuous_const)).mul (hR_cont.add continuous_const))
  have hdiff_le : σ ^ 2 - t ^ 2 ≤ ∫ w, f w * g w ∂(cubeProb m) := by
    have hpt : ∀ w, (R w) ^ 2 - t ^ 2 ≤ f w * g w := by
      intro w
      rw [hfg w]
      rcases le_total (R w) t with hrt | htr
      · rw [max_eq_left (by linarith), zero_mul]; nlinarith [hR_nn w]
      · rw [max_eq_right (by linarith)]; ring_nf; rfl
    have hR2_int : Integrable (fun w => (R w) ^ 2) (cubeProb m) :=
      integrable_of_continuous_cubeProb (hR_cont.pow 2)
    have hR2_sub_int : Integrable (fun w => (R w) ^ 2 - t ^ 2) (cubeProb m) :=
      hR2_int.sub (integrable_const (t ^ 2))
    have h1 := integral_mono hR2_sub_int hfg_int hpt
    rw [integral_sub hR2_int (integrable_const (t ^ 2)),
      hR2, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    exact h1
  have hg_bound : (∫ w, (g w) ^ 2 ∂(cubeProb m)) ≤ 5 * σ ^ 3 := by
    have hpt : ∀ w, (g w) ^ 2 ≤ (R w) ^ 4 / σ + 2 * σ * (R w) ^ 2 + σ ^ 3 := by
      intro w
      rw [hg_sq w]
      have h1 : R w * (R w + t) ^ 2 ≤ 2 * (R w) ^ 3 + 2 * σ ^ 2 * R w := by
        have ht_le : t ^ 2 ≤ σ ^ 2 := by nlinarith
        have hsq : (R w + t) ^ 2 ≤ 2 * (R w) ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (R w - t)]
        nlinarith [hR_nn w]
      have h2 : 2 * (R w) ^ 3 ≤ (R w) ^ 4 / σ + σ * (R w) ^ 2 := by
        have := sq_nonneg ((R w) ^ 2 - σ * R w)
        have hmul : 2 * σ * (R w) ^ 3 ≤ (R w) ^ 4 + σ ^ 2 * (R w) ^ 2 := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hmul hσ_pos.le
        field_simp [hσ_pos.ne'] at hdiv ⊢
        linarith
      have h3 : 2 * σ ^ 2 * R w ≤ σ * (R w) ^ 2 + σ ^ 3 := by
        have := sq_nonneg (R w - σ)
        nlinarith
      linarith
    have hi1 : Integrable (fun w => (R w) ^ 4 / σ) (cubeProb m) :=
      (integrable_of_continuous_cubeProb (hR_cont.pow 4)).div_const σ
    have hi2 : Integrable (fun w => 2 * σ * (R w) ^ 2) (cubeProb m) :=
      (integrable_of_continuous_cubeProb (hR_cont.pow 2)).const_mul (2 * σ)
    have hi12 : Integrable (fun w => (R w) ^ 4 / σ + 2 * σ * (R w) ^ 2) (cubeProb m) := hi1.add hi2
    have hi3 : Integrable (fun _ : Space m => σ ^ 3) (cubeProb m) := integrable_const (σ ^ 3)
    have hint_rhs : Integrable (fun w => (R w) ^ 4 / σ + 2 * σ * (R w) ^ 2 + σ ^ 3) (cubeProb m) :=
      hi12.add hi3
    have hle := integral_mono hg_int hint_rhs hpt
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_div, integral_const_mul, hR2, integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    have h4div : (∫ w, (R w) ^ 4 ∂(cubeProb m)) / σ ≤ 2 * σ ^ 3 := by
      rw [div_le_iff₀ hσ_pos]
      calc (∫ w, (R w) ^ 4 ∂(cubeProb m)) ≤ 2 * σ ^ 4 := hR4
        _ = 2 * σ ^ 3 * σ := by ring
    linarith
  have hcs := sq_integral_mul_le hf_int hg_int hfg_int
  have hcs' : (σ ^ 2 - t ^ 2) ^ 2 ≤
      (2 * ∫ x, max (0 : ℝ) (|linForm v x| - t) ∂(cubeProb m)) * (5 * σ ^ 3) := by
    have h0 : 0 ≤ σ ^ 2 - t ^ 2 := by nlinarith
    have hsq1 : (σ ^ 2 - t ^ 2) ^ 2 ≤ (∫ w, f w * g w ∂(cubeProb m)) ^ 2 := by nlinarith
    have hf_eq : (∫ w, (f w) ^ 2 ∂(cubeProb m)) =
        2 * ∫ x, max (0 : ℝ) (|linForm v x| - t) ∂(cubeProb m) := by
      simp_rw [hf_sq]; exact hexcess_eq.symm
    have hf_nn : 0 ≤ 2 * ∫ x, max (0 : ℝ) (|linForm v x| - t) ∂(cubeProb m) :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ => le_max_left _ _)
    calc (σ ^ 2 - t ^ 2) ^ 2
        ≤ (∫ w, f w * g w ∂(cubeProb m)) ^ 2 := hsq1
      _ ≤ (∫ w, (f w) ^ 2 ∂(cubeProb m)) * (∫ w, (g w) ^ 2 ∂(cubeProb m)) := hcs
      _ = (2 * ∫ x, max (0 : ℝ) (|linForm v x| - t) ∂(cubeProb m)) *
            (∫ w, (g w) ^ 2 ∂(cubeProb m)) := by rw [hf_eq]
      _ ≤ (2 * ∫ x, max (0 : ℝ) (|linForm v x| - t) ∂(cubeProb m)) * (5 * σ ^ 3) :=
          mul_le_mul_of_nonneg_left hg_bound hf_nn
  have hfac : (σ - t) ^ 2 * σ ^ 2 ≤ (σ ^ 2 - t ^ 2) ^ 2 := by
    have : (σ ^ 2 - t ^ 2) ^ 2 = (σ - t) ^ 2 * (σ + t) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have hmul : (σ - t) ^ 2 * σ ^ 2 ≤
      (10 * σ * ∫ x, max (0 : ℝ) (|linForm v x| - t) ∂(cubeProb m)) * σ ^ 2 := by
    nlinarith
  exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hσ_pos)

/-! ### Section 4: Parallelepiped Approximation, Signed Permutations, and Determinant Log Expansion -/

private lemma convexBody_image_frame {n : ℕ} (M : Frame n) : ConvexBody (M '' cube n) :=
  { compact := (Witnesses.cube_symmBody n).compact.image
      M.toLinearMap.continuous_of_finiteDimensional
    convex := (Witnesses.cube_symmBody n).convex.linear_image M.toLinearMap
    interiorNonempty := by
      obtain ⟨x₀, hx₀⟩ := (Witnesses.cube_symmBody n).interiorNonempty
      have hopen : IsOpen (M '' interior (cube n)) := by
        have heq : M '' interior (cube n) = M.symm ⁻¹' interior (cube n) := by
          ext y
          exact ⟨fun ⟨z, hz, hy⟩ => by rw [mem_preimage, ← hy, M.symm_apply_apply]; exact hz,
            fun h => ⟨M.symm y, h, M.apply_symm_apply y⟩⟩
        rw [heq]
        exact isOpen_interior.preimage M.symm.toLinearMap.continuous_of_finiteDimensional
      exact ⟨M x₀, interior_maximal (image_mono interior_subset) hopen ⟨x₀, hx₀, rfl⟩⟩ }

private lemma signedPerm_symm_image_cube {n : ℕ} {S : Frame n} (hS : signedPermutation S) :
    S.symm '' cube n = cube n := by
  rcases hS with ⟨σ, ε, hε, hSe⟩
  have hmem : ∀ x : Space n, S x ∈ cube n ↔ x ∈ cube n := by
    intro x
    simp only [mem_cube_iff]
    constructor
    · intro hx j
      have h := hx (σ.symm j)
      rw [hSe, abs_mul, hε, one_mul, Equiv.apply_symm_apply] at h
      exact h
    · intro hx i
      rw [hSe, abs_mul, hε, one_mul]
      exact hx (σ i)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem (S.symm x)).mp (by simpa using hx)
  · intro hy
    exact ⟨S y, (hmem y).mpr hy, S.symm_apply_apply y⟩

private lemma rowNormSum_comp_signedPerm {n : ℕ} (M S : Frame n) (hS : signedPermutation S) :
    rowNormSum (LinearMap.toMatrix' ((S.symm.trans M).toLinearMap - LinearMap.id)) =
      rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.toLinearMap)) := by
  rcases hS with ⟨σ, ε, hε, hSe⟩
  have hSsymm_basis : ∀ k : Fin n, S.symm (Pi.single k (1 : ℝ)) = ε k • Pi.single (σ k) (1 : ℝ) := by
    intro k
    apply S.injective
    rw [S.apply_symm_apply]
    ext j
    rw [hSe, Pi.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      have hsq : ε j * ε j = 1 := by
        have := sq_abs (ε j); rw [hε j] at this; nlinarith
      simp [hsq]
    · have hne : σ j ≠ σ k := fun h => hjk (σ.injective h)
      simp [hjk, hne]
  unfold rowNormSum
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hentry : ∀ k : Fin n,
      (LinearMap.toMatrix' ((S.symm.trans M).toLinearMap - LinearMap.id) i k) ^ 2 =
        (LinearMap.toMatrix' (M.toLinearMap - S.toLinearMap) i (σ k)) ^ 2 := by
    intro k
    have h1 : LinearMap.toMatrix' ((S.symm.trans M).toLinearMap - LinearMap.id) i k =
        ε k * LinearMap.toMatrix' (M.toLinearMap - S.toLinearMap) i (σ k) := by
      simp only [LinearMap.toMatrix'_apply, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, LinearMap.id_apply, Pi.sub_apply]
      have hSk : S (S.symm (Pi.single k (1 : ℝ))) = Pi.single k (1 : ℝ) := S.apply_symm_apply _
      conv_lhs => rw [← hSk]
      rw [hSsymm_basis k, map_smul, map_smul]
      simp [Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [h1, mul_pow, show (ε k) ^ 2 = 1 by rw [← sq_abs, hε k, one_pow], one_mul]
  simp_rw [hentry]
  exact Equiv.sum_comp σ (fun j => (LinearMap.toMatrix' (M.toLinearMap - S.toLinearMap) i j) ^ 2)

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht : 0 ≤ ∑ i ∈ t, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma frob_le_rowNormSum {m : ℕ} (B : Mat m) : frob B ≤ rowNormSum B := by
  have hr_nn : 0 ≤ rowNormSum B := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsq : frobSq B ≤ (rowNormSum B) ^ 2 := by
    calc frobSq B
        = ∑ i : Fin m, (Real.sqrt (∑ j : Fin m, (B i j) ^ 2)) ^ 2 := by
          unfold frobSq
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)).symm
      _ ≤ (∑ i : Fin m, Real.sqrt (∑ j : Fin m, (B i j) ^ 2)) ^ 2 :=
          sum_sq_le_sq_sum_nonneg Finset.univ _ fun _ _ => Real.sqrt_nonneg _
  calc frob B = Real.sqrt (frobSq B) := rfl
    _ ≤ Real.sqrt ((rowNormSum B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = rowNormSum B := Real.sqrt_sq hr_nn

private lemma sqNorm_mulVec_le {m : ℕ} (B : Mat m) (x : Space m) :
    sqNorm (B *ᵥ x) ≤ frobSq B * sqNorm x := by
  unfold sqNorm frobSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => B i j) x

private lemma det_one_add_pos_of_frob {m : ℕ} {B : Mat m} (hf : frob B ≤ 1 / 4) :
    0 < (1 + B).det := by
  let g : ℝ → ℝ := fun s => (1 + s • B).det
  have hg_cont : Continuous g := by
    have hrew : g = fun s => ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, ((1 : Mat m) (σ i) i + s * B (σ i) i) := by
      ext s
      simp only [g, Matrix.det_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hrew]
    fun_prop
  have hg0 : g 0 = 1 := by simp [g]
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0 := by
    intro s hs hzero
    obtain ⟨x, hx_ne, hx_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
    have hx_pos : 0 < sqNorm x := by
      have hex : ∃ i : Fin m, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx_ne (funext hall)
      rcases hex with ⟨i, hi⟩
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
    have hmul : x = -((s • B) *ᵥ x) := by
      have h1 : x + (s • B) *ᵥ x = 0 := by
        simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hx_eq
      exact eq_neg_of_add_eq_zero_left h1
    have hsq_eq : sqNorm x = sqNorm ((s • B) *ᵥ x) := by
      conv_lhs => rw [hmul]
      simp [sqNorm]
    have hfs : frobSq (s • B) = s ^ 2 * frobSq B := by
      unfold frobSq
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    have hle := sqNorm_mulVec_le (s • B) x
    rw [← hsq_eq, hfs] at hle
    have hfb : frobSq B ≤ 1 / 16 := by
      have := frob_sq B; nlinarith [frob_nonneg B]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hprod : s ^ 2 * frobSq B ≤ 1 / 16 := by nlinarith [frobSq_nonneg B]
    nlinarith
  by_contra hle
  push Not at hle
  have hg1 : g 1 ≤ 0 := by simpa [g] using hle
  have h0_mem : (0 : ℝ) ∈ Icc (g 1) (g 0) := ⟨hg1, by linarith⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn h0_mem
  exact hne s hs hgs

private lemma trace_mul_transpose {m : ℕ} (B : Mat m) : (B * Bᵀ).trace = frobSq B := by
  rw [Matrix.trace, frobSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, sq]

private lemma abs_log_det_one_add_sub_trace {m : ℕ} {B : Mat m} (hf : frob B ≤ 1 / 6) :
    |Real.log (1 + B).det - B.trace| ≤ 5 * frobSq B := by
  have hdet_pos : 0 < (1 + B).det := det_one_add_pos_of_frob (by linarith)
  set A : Mat m := (1 + B) * (1 + B)ᵀ
  have hA_symm : Aᵀ = A := by
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hA_sub : A - 1 = B + Bᵀ + B * Bᵀ := by
    dsimp only [A]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  have hfA : frob (A - 1) ≤ 3 * frob B := by
    rw [hA_sub]
    have h1 := frob_add_le (B + Bᵀ) (B * Bᵀ)
    have h2 := frob_add_le B Bᵀ
    have h3 := frob_mul_le B Bᵀ
    rw [frob_transpose] at h2 h3
    nlinarith [frob_nonneg B]
  have hfA_half : frob (A - 1) ≤ 1 / 2 := by linarith
  have hA_pd : A.PosDef := posDef_of_symm_frob_sub_one_le hA_symm hfA_half
  have hlogA := abs_log_det_sub_trace_sub_n_le hA_pd hfA_half
  have hdetA : Real.log A.det = 2 * Real.log (1 + B).det := by
    dsimp only [A]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.log_pow]
    push_cast; ring
  have htrA : A.trace - (m : ℝ) = 2 * B.trace + frobSq B := by
    have h1 : A.trace - (m : ℝ) = (A - 1).trace := by
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    rw [h1, hA_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_transpose, trace_mul_transpose]
    ring
  have hfA_sq : frobSq (A - 1) ≤ 9 * frobSq B := by
    rw [← frob_sq, ← frob_sq]
    nlinarith [frob_nonneg (A - 1), frob_nonneg B]
  rw [hdetA, htrA] at hlogA
  have htri : |2 * (Real.log (1 + B).det - B.trace)| ≤ 10 * frobSq B := by
    have hsub : 2 * (Real.log (1 + B).det - B.trace) =
        (2 * Real.log (1 + B).det - (2 * B.trace + frobSq B)) + frobSq B := by ring
    rw [hsub]
    calc |(2 * Real.log (1 + B).det - (2 * B.trace + frobSq B)) + frobSq B|
        ≤ |2 * Real.log (1 + B).det - (2 * B.trace + frobSq B)| + |frobSq B| := abs_add_le _ _
      _ ≤ frobSq (A - 1) + frobSq B := by
          rw [abs_of_nonneg (frobSq_nonneg B)]; linarith
      _ ≤ 10 * frobSq B := by linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
  linarith

private lemma frame_apply_eq_one_add_mulVec {n : ℕ} (M₁ : Frame n) (x : Space n) :
    M₁ x = (1 + (LinearMap.toMatrix' M₁.toLinearMap - 1)) *ᵥ x := by
  have h1 : (1 : Mat n) + (LinearMap.toMatrix' M₁.toLinearMap - 1) =
      LinearMap.toMatrix' M₁.toLinearMap := by abel
  rw [h1]
  simp

private lemma det_one_add_eq_frame_det {n : ℕ} (M₁ : Frame n) :
    (1 + (LinearMap.toMatrix' M₁.toLinearMap - 1)).det = M₁.det.val := by
  have h1 : (1 : Mat n) + (LinearMap.toMatrix' M₁.toLinearMap - 1) =
      LinearMap.toMatrix' M₁.toLinearMap := by abel
  rw [h1, LinearMap.det_toMatrix']
  exact (LinearEquiv.coe_det M₁).symm

private lemma exists_good_parallelepiped {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)}
    (hK : SymmBody K) (hsub : K ⊆ cube n)
    {c_rf : ℝ} (hc_rf : 0 < c_rf)
    (hrowfit : ∀ (M : Frame n),
      c_rf * min 1 (⨅ S : {S : Frame n // signedPermutation S},
        rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap))) ≤
        tv (unif (cube n)) (unif (M '' cube n)))
    (ha_pos : 0 < missingFrac K)
    (ha_rf : 3 * missingFrac K < c_rf / 2)
    (ha_frob : (3 / c_rf + 1) * missingFrac K ≤ 1 / 6)
    (ha_tenth : missingFrac K ≤ 1 / 10) :
    let C_row : ℝ := 3 / c_rf + 1
    ∃ (M₁ : Frame n) (B : Mat n),
      B = LinearMap.toMatrix' M₁.toLinearMap - 1 ∧
      tv (unif K) (unif (M₁ '' cube n)) ≤ 2 * distCube (unif K) ∧
      rowNormSum B ≤ C_row * missingFrac K ∧
      0 < (1 + B).det ∧
      |(1 + B).det - volFrac K| ≤ 4 * distCube (unif K) ∧
      |(∑ i : Fin n, -B i i) - missingFrac K| ≤
        8 * distCube (unif K) + (1 + 5 * C_row ^ 2) * (missingFrac K) ^ 2 := by
  intro C_row
  set a : ℝ := missingFrac K
  set p : ℝ := volFrac K
  set d : ℝ := distCube (unif K)
  change 0 < a at ha_pos
  change 3 * a < c_rf / 2 at ha_rf
  change C_row * a ≤ 1 / 6 at ha_frob
  change a ≤ 1 / 10 at ha_tenth
  have hbb := basic_body_bounds hn hK hsub
  have hd_nn : 0 ≤ d := hbb.2.2.2.2.1
  have hd_le_a : d ≤ a := hbb.2.2.2.2.2.1
  -- Step 1: Choose M : Frame n with tv (unif K) (unif (M '' cube n)) ≤ 2 * d
  have hex_M : ∃ M : Frame n, tv (unif K) (unif (M '' cube n)) ≤ 2 * d := by
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · obtain ⟨M, hKM⟩ := (RowFitBody.distCube_unif_eq_zero_iff_parallelotope hn hK).mp hd0.symm
      refine ⟨M, ?_⟩
      rw [← hKM, ← hd0, mul_zero]
      simp [tv]
    · have hlt : d < 2 * d := by linarith
      unfold d distCube at hlt
      obtain ⟨M, hM⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨M, hM.le⟩
  obtain ⟨M, hM_tv⟩ := hex_M
  -- Step 2: Triangle inequality gives tv (unif (cube n)) (unif (M '' cube n)) ≤ 3 * a
  have htv_Q_K : tv (unif (cube n)) (unif K) = a := by
    rw [tv_unif_overlap (Witnesses.cube_symmBody n).toConvexBody hK.toConvexBody,
      inter_eq_right.mpr hsub, Witnesses.vol_cube]
    have hvol_le : vol K ≤ (2 : ℝ) ^ n := by
      have := hbb.2.1; unfold volFrac at this
      exact (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp this
    rw [max_eq_left hvol_le]; rfl
  have hint_unif : ∀ {L : Set (Space n)}, ConvexBody L → Integrable (unif L) := fun hL => by
    rw [unif, integrable_indicator_iff hL.compact.isClosed.measurableSet]
    exact continuousOn_const.integrableOn_compact hL.compact
  have htv_Q_M : tv (unif (cube n)) (unif (M '' cube n)) ≤ 3 * a := by
    have htri : tv (unif (cube n)) (unif (M '' cube n)) ≤
        tv (unif (cube n)) (unif K) + tv (unif K) (unif (M '' cube n)) := by
      unfold tv
      have h1 : Integrable (fun x => |unif (cube n) x - unif K x|) :=
        ((hint_unif (Witnesses.cube_symmBody n).toConvexBody).sub (hint_unif hK.toConvexBody)).abs
      have h2 : Integrable (fun x => |unif K x - unif (M '' cube n) x|) :=
        ((hint_unif hK.toConvexBody).sub (hint_unif (convexBody_image_frame M))).abs
      have h3 : Integrable (fun x => |unif (cube n) x - unif (M '' cube n) x|) :=
        ((hint_unif (Witnesses.cube_symmBody n).toConvexBody).sub (hint_unif (convexBody_image_frame M))).abs
      have hle : (∫ x, |unif (cube n) x - unif (M '' cube n) x|) ≤
          (∫ x, |unif (cube n) x - unif K x|) + (∫ x, |unif K x - unif (M '' cube n) x|) := by
        rw [← integral_add h1 h2]
        refine integral_mono h3 (h1.add h2) fun x => ?_
        simpa [sub_add_sub_cancel] using
          abs_add_le (unif (cube n) x - unif K x) (unif K x - unif (M '' cube n) x)
      linarith
    linarith
  -- Step 3: Apply lem_rowfit to extract signed permutation S
  set dRow : ℝ := ⨅ S : {S : Frame n // signedPermutation S},
    rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap))
  have hdRow_le : dRow ≤ 3 * a / c_rf := by
    have hrf := (hrowfit M).trans htv_Q_M
    have hmin_le : min 1 dRow ≤ 3 * a / c_rf := (le_div_iff₀ hc_rf).mpr (by linarith)
    have hlt1 : 3 * a / c_rf < 1 := (div_lt_one hc_rf).mpr (by linarith)
    rcases le_total 1 dRow with h1 | h1
    · rw [min_eq_left h1] at hmin_le; linarith
    · rwa [min_eq_right h1] at hmin_le
  have : Nonempty {S : Frame n // signedPermutation S} :=
    ⟨⟨LinearEquiv.refl ℝ (Space n), Equiv.refl _, fun _ => 1, fun _ => by simp, fun _ _ => by simp⟩⟩
  obtain ⟨S, hS_lt⟩ := exists_lt_of_ciInf_lt (show dRow < dRow + a by linarith)
  let M₁ : Frame n := S.val.symm.trans M
  let B : Mat n := LinearMap.toMatrix' M₁.toLinearMap - 1
  have himg_eq : M₁ '' cube n = M '' cube n := by
    change (M ∘ S.val.symm) '' cube n = M '' cube n
    rw [Set.image_comp, signedPerm_symm_image_cube S.property]
  have hM₁_tv : tv (unif K) (unif (M₁ '' cube n)) ≤ 2 * d := by rwa [himg_eq]
  have hB_row : rowNormSum B ≤ C_row * a := by
    have hB_eq : B = LinearMap.toMatrix' (M₁.toLinearMap - LinearMap.id) := by
      simp only [B, map_sub, LinearMap.toMatrix'_id]
    rw [hB_eq, rowNormSum_comp_signedPerm M S.val S.property]
    have hC : 3 * a / c_rf + a = C_row * a := by dsimp only [C_row]; ring
    linarith
  have hfB : frob B ≤ 1 / 6 := (frob_le_rowNormSum B).trans (hB_row.trans ha_frob)
  have hdet_pos : 0 < (1 + B).det := det_one_add_pos_of_frob (by linarith)
  -- Step 4: |(1 + B).det - p| ≤ 4 * d from overlap formula
  have hvolP : vol (M₁ '' cube n) = (1 + B).det * (2 : ℝ) ^ n := by
    rw [vol_image_frame, Witnesses.vol_cube, ← det_one_add_eq_frame_det M₁, abs_of_pos hdet_pos]
  have hdet_diff : |(1 + B).det - p| ≤ 4 * d := by
    have hov := tv_unif_overlap hK.toConvexBody (convexBody_image_frame M₁)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hvolK : vol K = p * (2 : ℝ) ^ n := by
      dsimp only [p, volFrac]; exact (div_mul_cancel₀ _ h2pos.ne').symm
    have hKP_le : vol (K ∩ M₁ '' cube n) ≤ min (vol K) (vol (M₁ '' cube n)) := by
      refine le_min ?_ ?_
      · exact measureReal_mono inter_subset_left hK.compact.measure_lt_top.ne
      · exact measureReal_mono inter_subset_right (convexBody_image_frame M₁).compact.measure_lt_top.ne
    have hmax_pos : 0 < max (vol K) (vol (M₁ '' cube n)) :=
      lt_of_lt_of_le hK.vol_pos (le_max_left _ _)
    have hmin_ge : (1 - 2 * d) * max (vol K) (vol (M₁ '' cube n)) ≤ min (vol K) (vol (M₁ '' cube n)) := by
      have h1 : 1 - 2 * d ≤ vol (K ∩ M₁ '' cube n) / max (vol K) (vol (M₁ '' cube n)) := by linarith
      have h2 := (le_div_iff₀ hmax_pos).mp h1
      linarith
    have hmax_le : max (vol K) (vol (M₁ '' cube n)) ≤ 2 * (2 : ℝ) ^ n := by
      have hmin_le : min (vol K) (vol (M₁ '' cube n)) ≤ (2 : ℝ) ^ n := by
        calc min (vol K) (vol (M₁ '' cube n)) ≤ vol K := min_le_left _ _
          _ = p * (2 : ℝ) ^ n := hvolK
          _ ≤ 1 * (2 : ℝ) ^ n := by nlinarith [hbb.2.1]
          _ = (2 : ℝ) ^ n := one_mul _
      have hd_half : 1 / 2 ≤ 1 - 2 * d := by linarith
      nlinarith
    have habs_vol : |vol (M₁ '' cube n) - vol K| ≤ 2 * d * max (vol K) (vol (M₁ '' cube n)) := by
      rcases le_total (vol K) (vol (M₁ '' cube n)) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle] at hmin_ge
        rw [max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · rw [max_eq_left hle, min_eq_right hle] at hmin_ge
        rw [max_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith
    have hscale : |vol (M₁ '' cube n) - vol K| = |(1 + B).det - p| * (2 : ℝ) ^ n := by
      rw [hvolP, hvolK, ← sub_mul, abs_mul, abs_of_pos h2pos]
    rw [hscale] at habs_vol
    have hmul : |(1 + B).det - p| * (2 : ℝ) ^ n ≤ (4 * d) * (2 : ℝ) ^ n := by
      have : 2 * d * max (vol K) (vol (M₁ '' cube n)) ≤ 2 * d * (2 * (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hmax_le (by linarith)
      linarith
    exact le_of_mul_le_mul_right hmul h2pos
  -- Step 5: |∑ (-B i i) - a| ≤ 8 * d + (1 + 5 * C_row^2) * a^2
  have htr_est : |(∑ i : Fin n, -B i i) - a| ≤ 8 * d + (1 + 5 * C_row ^ 2) * a ^ 2 := by
    have hlog_det := abs_log_det_one_add_sub_trace hfB
    have htr_neg : B.trace = -(∑ i : Fin n, -B i i) := by
      rw [Matrix.trace, Finset.sum_neg_distrib, neg_neg]; rfl
    have hp_ge9 : 9 / 10 ≤ p := by
      have ha_def : a = 1 - p := rfl
      linarith
    have hp_ge : 1 / 2 ≤ p := by linarith
    have hdet_ge : 1 / 2 ≤ (1 + B).det := by
      have := (abs_le.mp hdet_diff).1
      linarith
    have hlog_diff : |Real.log (1 + B).det - Real.log p| ≤ 8 * d := by
      have := abs_log_sub_log_le_two hdet_ge hp_ge
      linarith
    have hlog_p : |Real.log p + a| ≤ a ^ 2 := by
      have hp_eq : p = 1 + (-a) := by
        have ha_def : a = 1 - p := rfl
        linarith
      rw [hp_eq]
      have ha_half : |-a| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos ha_pos]; linarith
      simpa [sub_neg_eq_add, neg_sq] using abs_log_one_add_sub_le_sq ha_half
    have hfB_sq : frobSq B ≤ C_row ^ 2 * a ^ 2 := by
      rw [← frob_sq]
      have hle : frob B ≤ C_row * a := (frob_le_rowNormSum B).trans hB_row
      nlinarith [frob_nonneg B]
    have hsplit : (∑ i : Fin n, -B i i) - a =
        (Real.log (1 + B).det - B.trace) - (Real.log (1 + B).det - Real.log p) -
          (Real.log p + a) := by
      rw [htr_neg]; ring
    rw [hsplit]
    have htri1 := abs_sub (Real.log (1 + B).det - B.trace) (Real.log (1 + B).det - Real.log p)
    have htri2 := abs_sub ((Real.log (1 + B).det - B.trace) - (Real.log (1 + B).det - Real.log p))
      (Real.log p + a)
    calc |(Real.log (1 + B).det - B.trace) - (Real.log (1 + B).det - Real.log p) -
            (Real.log p + a)|
        ≤ |(Real.log (1 + B).det - B.trace) - (Real.log (1 + B).det - Real.log p)| +
            |Real.log p + a| := htri2
      _ ≤ |Real.log (1 + B).det - B.trace| + |Real.log (1 + B).det - Real.log p| +
            |Real.log p + a| := by linarith
      _ ≤ 5 * frobSq B + 8 * d + a ^ 2 := by linarith
      _ ≤ 8 * d + (1 + 5 * C_row ^ 2) * a ^ 2 := by nlinarith
  exact ⟨M₁, B, rfl, hM₁_tv, hB_row, hdet_pos, hdet_diff, htr_est⟩

/-! ### Section 5: Escape Events, Pairwise Bound, Shear Control, and Truncated Matrix `B₀` -/

private def offDiagNorm {m : ℕ} (B : Mat m) (i : Fin m) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.univ.erase i, (B i j) ^ 2)

private lemma offDiagNorm_nonneg {m : ℕ} (B : Mat m) (i : Fin m) : 0 ≤ offDiagNorm B i :=
  Real.sqrt_nonneg _

private lemma offDiagNorm_sq {m : ℕ} (B : Mat m) (i : Fin m) :
    (offDiagNorm B i) ^ 2 = ∑ j ∈ Finset.univ.erase i, (B i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma offDiagNorm_le_rowNorm {m : ℕ} (B : Mat m) (i : Fin m) :
    offDiagNorm B i ≤ Real.sqrt (∑ j : Fin m, (B i j) ^ 2) := by
  refine Real.sqrt_le_sqrt ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
    fun _ _ _ => sq_nonneg _

private lemma abs_diag_le_rowNorm {m : ℕ} (B : Mat m) (i : Fin m) :
    |B i i| ≤ Real.sqrt (∑ j : Fin m, (B i j) ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (B i j)) (Finset.mem_univ i))

private def escapeSet {m : ℕ} (B : Mat m) (i : Fin m) : Set (Space m) :=
  {x : Space m | 1 < |((1 + B) *ᵥ x) i|}

private lemma measurableSet_escapeSet {m : ℕ} (B : Mat m) (i : Fin m) :
    MeasurableSet (escapeSet B i) := by
  have hcont : Continuous (fun x : Space m => |((1 + B) *ᵥ x) i|) := by
    have hlin : Continuous (fun x : Space m => ∑ j : Fin m, (1 + B) i j * x j) := by fun_prop
    simpa [Matrix.mulVec, dotProduct] using hlin.abs
  exact measurableSet_lt measurable_const hcont.measurable

private lemma escapeSet_union_eq_notMem {n : ℕ} (M₁ : Frame n) :
    let B : Mat n := LinearMap.toMatrix' M₁.toLinearMap - 1
    (⋃ i : Fin n, escapeSet B i) = {x : Space n | M₁ x ∉ cube n} := by
  intro B
  ext x
  simp only [mem_iUnion, escapeSet, mem_ofPred_eq, mem_cube_iff, not_forall, not_le]
  have heq : ∀ i, ((1 + B) *ᵥ x) i = M₁ x i := fun i =>
    congrFun (frame_apply_eq_one_add_mulVec M₁ x).symm i
  simp_rw [heq]

private lemma escapeProb_union_le_tv {n : ℕ} {K : Set (Space n)} (hK : ConvexBody K)
    (hsub : K ⊆ cube n) (M₁ : Frame n) :
    let B : Mat n := LinearMap.toMatrix' M₁.toLinearMap - 1
    (cubeProb n).real (⋃ i : Fin n, escapeSet B i) ≤ tv (unif K) (unif (M₁ '' cube n)) := by
  intro B
  rw [escapeSet_union_eq_notMem M₁]
  let G : Set (Space n) := {x : Space n | M₁ x ∈ cube n}
  have hGm : MeasurableSet G :=
    (measurableSet_cube n).preimage M₁.toLinearMap.continuous_of_finiteDimensional.measurable
  have himg : M₁ '' (G ∩ cube n) = cube n ∩ M₁ '' cube n := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨hx1, ⟨x, hx2, rfl⟩⟩
    · rintro ⟨hy1, x, hx2, rfl⟩; exact ⟨x, ⟨hy1, hx2⟩, rfl⟩
  have hvol_inter : vol (cube n ∩ M₁ '' cube n) = |M₁.det.val| * vol (G ∩ cube n) := by
    rw [← himg, vol_image_frame]
  have hprob_G : (cubeProb n).real G = (vol (cube n))⁻¹ * vol (G ∩ cube n) := by
    rw [cubeProb, measureReal_ennreal_smul_apply,
      measureReal_restrict_apply' (measurableSet_cube n), Witnesses.vol_cube,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    rfl
  have hcompl : (cubeProb n).real G + (cubeProb n).real {x : Space n | M₁ x ∉ cube n} = 1 := by
    change (cubeProb n).real G + (cubeProb n).real Gᶜ = 1
    rw [measureReal_add_measureReal_compl hGm, probReal_univ]
  have hvolQ_pos : 0 < vol (cube n) := (Witnesses.cube_symmBody n).vol_pos
  have hvolP_pos : 0 < vol (M₁ '' cube n) := (convexBody_image_frame M₁).vol_pos
  have hvol_cube_inter : vol (cube n ∩ M₁ '' cube n) =
      vol (M₁ '' cube n) * (1 - (cubeProb n).real {x : Space n | M₁ x ∉ cube n}) := by
    rw [hvol_inter, vol_image_frame]
    have h1 : (cubeProb n).real G = 1 - (cubeProb n).real {x : Space n | M₁ x ∉ cube n} := by linarith
    rw [hprob_G] at h1
    have hG_eq : vol (G ∩ cube n) = vol (cube n) * (1 - (cubeProb n).real {x : Space n | M₁ x ∉ cube n}) := by
      calc vol (G ∩ cube n) = vol (cube n) * ((vol (cube n))⁻¹ * vol (G ∩ cube n)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hvolQ_pos.ne', one_mul]
        _ = vol (cube n) * (1 - (cubeProb n).real {x : Space n | M₁ x ∉ cube n}) := by rw [h1]
    rw [hG_eq]; ring
  have hKP_le : vol (K ∩ M₁ '' cube n) ≤ vol (cube n ∩ M₁ '' cube n) :=
    measureReal_mono (inter_subset_inter_left _ hsub)
      (measure_ne_top_of_subset inter_subset_left (Witnesses.cube_symmBody n).compact.measure_lt_top.ne)
  have hmax_ge : vol (M₁ '' cube n) ≤ max (vol K) (vol (M₁ '' cube n)) := le_max_right _ _
  have hdiv_le : vol (K ∩ M₁ '' cube n) / max (vol K) (vol (M₁ '' cube n)) ≤
      vol (cube n ∩ M₁ '' cube n) / vol (M₁ '' cube n) := by
    calc vol (K ∩ M₁ '' cube n) / max (vol K) (vol (M₁ '' cube n))
        ≤ vol (cube n ∩ M₁ '' cube n) / max (vol K) (vol (M₁ '' cube n)) :=
          div_le_div_of_nonneg_right hKP_le (le_trans hvolP_pos.le hmax_ge)
      _ ≤ vol (cube n ∩ M₁ '' cube n) / vol (M₁ '' cube n) :=
          div_le_div_of_nonneg_left measureReal_nonneg hvolP_pos hmax_ge
  rw [tv_unif_overlap hK (convexBody_image_frame M₁)]
  rw [hvol_cube_inter, mul_div_cancel_left₀ _ hvolP_pos.ne'] at hdiv_le
  linarith

private lemma sum_measureReal_le_union_add_pairs {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} [IsFiniteMeasure μ] (s : Finset ι) (E : ι → Set α)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    (∑ i ∈ s, μ.real (E i)) ≤
      μ.real (⋃ i ∈ s, E i) + ∑ i ∈ s, ∑ j ∈ s.erase i, μ.real (E i ∩ E j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hEt : ∀ i ∈ t, MeasurableSet (E i) := fun i hi => hE i (Finset.mem_insert_of_mem hi)
    have hEa : MeasurableSet (E a) := hE a (Finset.mem_insert_self a t)
    have hUt : MeasurableSet (⋃ i ∈ t, E i) :=
      Finset.measurableSet_biUnion t fun i hi => hEt i hi
    have hih := ih hEt
    have huni : (⋃ i ∈ insert a t, E i) = E a ∪ (⋃ i ∈ t, E i) := by
      ext x; simp [Finset.mem_insert]
    have hadd : μ.real (E a ∪ ⋃ i ∈ t, E i) + μ.real (E a ∩ ⋃ i ∈ t, E i) =
        μ.real (E a) + μ.real (⋃ i ∈ t, E i) :=
      measureReal_union_add_inter (h₁ := measure_ne_top μ _) (h₂ := measure_ne_top μ _) hUt
    have hinter_le : μ.real (E a ∩ ⋃ i ∈ t, E i) ≤ ∑ j ∈ t, μ.real (E a ∩ E j) := by
      have heq : E a ∩ ⋃ i ∈ t, E i = ⋃ j ∈ t, (E a ∩ E j) := by ext x; simp
      rw [heq]
      clear ih hih hEt hUt huni hadd heq hat hE hEa
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hbu ihu =>
        have h1 : (⋃ j ∈ insert b u, E a ∩ E j) = (E a ∩ E b) ∪ ⋃ j ∈ u, E a ∩ E j := by
          ext x; simp [Finset.mem_insert]
        rw [h1, Finset.sum_insert hbu]
        exact (measureReal_union_le _ _).trans (add_le_add le_rfl ihu)
    have hpair_ge : (∑ j ∈ t, μ.real (E a ∩ E j)) +
        (∑ i ∈ t, ∑ j ∈ t.erase i, μ.real (E i ∩ E j)) ≤
        ∑ i ∈ insert a t, ∑ j ∈ (insert a t).erase i, μ.real (E i ∩ E j) := by
      rw [Finset.sum_insert hat, Finset.erase_insert hat]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => measureReal_nonneg)
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,
        Finset.mem_insert_of_mem (Finset.mem_erase.mp hj).2⟩
    rw [Finset.sum_insert hat, huni]
    linarith

private lemma escapePair_le {n : ℕ} {B : Mat n} {i j : Fin n} (hij : i ≠ j)
    (hi : |B i i| ≤ 1 / 4) (hj : |B j j| ≤ 1 / 4) :
    (cubeProb n).real (escapeSet B i ∩ escapeSet B j) ≤
      4 * (|B i i| + offDiagNorm B i) * (|B j j| + offDiagNorm B j) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Fin.pos i)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hij.symm
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Fin.pos j₀)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  -- Map (a, b, w) ↦ i.insertNth a (j₀.insertNth b w)
  let ui : Space m := fun r => B i (i.succAbove (j₀.succAbove r))
  let uj : Space m := fun r => B j (i.succAbove (j₀.succAbove r))
  let ci : Space m → ℝ := fun w => |B i i| + |B i j| + |linForm ui w|
  let cj : Space m → ℝ := fun w => |B j j| + |B j i| + |linForm uj w|
  have hci_nn : ∀ w, 0 ≤ ci w := fun w => by dsimp only [ci]; positivity
  have hcj_nn : ∀ w, 0 ≤ cj w := fun w => by dsimp only [cj]; positivity
  have hci_cont : Continuous ci :=
    (continuous_const.add continuous_const).add (continuous_linForm ui).abs
  have hcj_cont : Continuous cj :=
    (continuous_const.add continuous_const).add (continuous_linForm uj).abs
  have hcoord : ∀ (a b : ℝ) (w : Space m),
      let z := i.insertNth a (j₀.insertNth b w)
      ((1 + B) *ᵥ z) i = (1 + B i i) * a + B i j * b + linForm ui w ∧
      ((1 + B) *ᵥ z) j = B j i * a + (1 + B j j) * b + linForm uj w := by
    intro a b w z
    have hsum_split : ∀ (f : Fin (m + 2) → ℝ),
        (∑ l : Fin (m + 2), f l) =
          f i + f j + ∑ r : Fin m, f (i.succAbove (j₀.succAbove r)) := by
      intro f
      rw [i.sum_univ_succAbove f, j₀.sum_univ_succAbove (fun q => f (i.succAbove q)), hj₀]
      ring
    have hzi : z i = a := by simp [z, Fin.insertNth_apply_same]
    have hzj : z j = b := by
      dsimp only [z]; rw [← hj₀, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    have hzr : ∀ r : Fin m, z (i.succAbove (j₀.succAbove r)) = w r := fun r => by
      dsimp only [z]; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    constructor
    · simp only [Matrix.mulVec, dotProduct]
      rw [hsum_split]
      have h1 : (1 + B) i i * z i = (1 + B i i) * a := by simp [hzi]
      have h2 : (1 + B) i j * z j = B i j * b := by simp [hzj, hij]
      have h3 : (∑ r : Fin m, (1 + B) i (i.succAbove (j₀.succAbove r)) *
          z (i.succAbove (j₀.succAbove r))) = linForm ui w := by
        unfold linForm
        refine Finset.sum_congr rfl fun r _ => ?_
        have hne : i ≠ i.succAbove (j₀.succAbove r) := (i.succAbove_ne _).symm
        simp [hne, hzr r, ui]
      rw [h1, h2, h3]
    · simp only [Matrix.mulVec, dotProduct]
      rw [hsum_split]
      have h1 : (1 + B) j i * z i = B j i * a := by simp [hzi, hij.symm]
      have h2 : (1 + B) j j * z j = (1 + B j j) * b := by simp [hzj]
      have h3 : (∑ r : Fin m, (1 + B) j (i.succAbove (j₀.succAbove r)) *
          z (i.succAbove (j₀.succAbove r))) = linForm uj w := by
        unfold linForm
        refine Finset.sum_congr rfl fun r _ => ?_
        have hne : j ≠ i.succAbove (j₀.succAbove r) := by
          rw [← hj₀]; intro h; exact (j₀.succAbove_ne r).symm (i.succAbove_right_injective h)
        simp [hne, hzr r, uj]
      rw [h1, h2, h3]
  -- Pointwise domination on the cube: 1_{E_i ∩ E_j}(z) ≤ 1_{1 - |a| < ci(w)} * 1_{1 - |b| < cj(w)}
  let ψ : ℝ → ℝ → Space m → ℝ := fun a b w =>
    ({t : ℝ | 1 - |t| < ci w}.indicator (fun _ => (1 : ℝ)) a) *
      ({t : ℝ | 1 - |t| < cj w}.indicator (fun _ => (1 : ℝ)) b)
  have hpt_le : ∀ (a b : ℝ) (w : Space m), |a| ≤ 1 → |b| ≤ 1 →
      (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
        (i.insertNth a (j₀.insertNth b w)) ≤ ψ a b w := by
    intro a b w ha hb
    by_cases hmem : i.insertNth a (j₀.insertNth b w) ∈ escapeSet B i ∩ escapeSet B j
    · rw [indicator_of_mem hmem]
      obtain ⟨hzi, hzj⟩ := hcoord a b w
      have h1 : 1 < |(1 + B i i) * a + B i j * b + linForm ui w| := by
        simpa [escapeSet, hzi] using hmem.1
      have h2 : 1 < |B j i * a + (1 + B j j) * b + linForm uj w| := by
        simpa [escapeSet, hzj] using hmem.2
      have h1_lt : 1 - |a| < ci w := by
        have htri : |(1 + B i i) * a + B i j * b + linForm ui w| ≤
            |(1 + B i i) * a| + |B i j * b| + |linForm ui w| := by
          linarith [abs_add_le ((1 + B i i) * a + B i j * b) (linForm ui w),
            abs_add_le ((1 + B i i) * a) (B i j * b)]
        have hpos1 : 0 ≤ 1 + B i i := by linarith [(abs_le.mp hi).1]
        rw [abs_mul, abs_of_nonneg hpos1, abs_mul] at htri
        have hBi : B i i * |a| ≤ |B i i| := by
          calc B i i * |a| ≤ |B i i| * |a| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
            _ ≤ |B i i| * 1 := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
            _ = |B i i| := mul_one _
        have hBij : |B i j| * |b| ≤ |B i j| := mul_le_of_le_one_right (abs_nonneg _) hb
        dsimp only [ci]; linarith
      have h2_lt : 1 - |b| < cj w := by
        have htri : |B j i * a + (1 + B j j) * b + linForm uj w| ≤
            |B j i * a| + |(1 + B j j) * b| + |linForm uj w| := by
          linarith [abs_add_le (B j i * a + (1 + B j j) * b) (linForm uj w),
            abs_add_le (B j i * a) ((1 + B j j) * b)]
        have hpos2 : 0 ≤ 1 + B j j := by linarith [(abs_le.mp hj).1]
        rw [abs_mul, abs_mul, abs_of_nonneg hpos2] at htri
        have hBj : B j j * |b| ≤ |B j j| := by
          calc B j j * |b| ≤ |B j j| * |b| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
            _ ≤ |B j j| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ = |B j j| := mul_one _
        have hBji : |B j i| * |a| ≤ |B j i| := mul_le_of_le_one_right (abs_nonneg _) ha
        dsimp only [cj]; linarith
      dsimp only [ψ]
      rw [indicator_of_mem h1_lt, indicator_of_mem h2_lt, mul_one]
    · rw [indicator_of_notMem hmem]
      exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) a)
        (indicator_nonneg (fun _ _ => zero_le_one) b)
  -- Express probability as double split integral and bound by ∫ w, ci w * cj w
  have hEij_m : MeasurableSet (escapeSet B i ∩ escapeSet B j) :=
    (measurableSet_escapeSet B i).inter (measurableSet_escapeSet B j)
  have hprob_eq : (cubeProb (m + 2)).real (escapeSet B i ∩ escapeSet B j) =
      ∫ x, (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ)) x ∂(cubeProb (m + 2)) := by
    rw [integral_indicator hEij_m, setIntegral_const, smul_eq_mul, mul_one]
  have hprob_le_int : (cubeProb (m + 2)).real (escapeSet B i ∩ escapeSet B j) ≤
      ∫ w : Space m, ci w * cj w ∂(cubeProb m) := by
    rw [hprob_eq, integral_split i]
    have hint1 : Integrable (fun p : ℝ × Space (m + 1) =>
        (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ)) (i.insertNth p.1 p.2))
        (mu1.prod (cubeProb (m + 1))) := by
      have h1 : Integrable ((escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ)))
          (cubeProb (m + 2)) := (integrable_const (1 : ℝ)).indicator hEij_m
      have h2 := (measurePreserving_split i).symm.integrable_comp_of_integrable h1
      simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk] using h2
    rw [integral_prod_symm _ hint1]
    have hsplit2 : (∫ y : Space (m + 1),
        (∫ a : ℝ, (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
          (i.insertNth a y) ∂mu1) ∂(cubeProb (m + 1))) =
        ∫ q : ℝ × Space m,
          (∫ a : ℝ, (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
            (i.insertNth a (j₀.insertNth q.1 q.2)) ∂mu1) ∂(mu1.prod (cubeProb m)) :=
      integral_split j₀ _
    rw [hsplit2]
    have hint2 : Integrable (fun q : ℝ × Space m =>
        ∫ a : ℝ, (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
          (i.insertNth a (j₀.insertNth q.1 q.2)) ∂mu1) (mu1.prod (cubeProb m)) := by
      have h1 : Integrable (fun y : Space (m + 1) =>
          ∫ a : ℝ, (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
            (i.insertNth a y) ∂mu1) (cubeProb (m + 1)) := hint1.integral_prod_right
      have h2 := (measurePreserving_split j₀).symm.integrable_comp_of_integrable h1
      simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk] using h2
    rw [integral_prod_symm _ hint2]
    refine integral_mono_ae hint2.integral_prod_right
      (integrable_of_continuous_cubeProb (hci_cont.mul hcj_cont)) (Eventually.of_forall fun w => ?_)
    have hmeas_a : MeasurableSet {t : ℝ | 1 - |t| < ci w} :=
      measurableSet_lt (measurable_const.sub continuous_abs.measurable) measurable_const
    have hmeas_b : MeasurableSet {t : ℝ | 1 - |t| < cj w} :=
      measurableSet_lt (measurable_const.sub continuous_abs.measurable) measurable_const
    have hinner_le : ∀ b : ℝ, |b| ≤ 1 →
        (∫ a : ℝ, (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
          (i.insertNth a (j₀.insertNth b w)) ∂mu1) ≤
          ci w * ({t : ℝ | 1 - |t| < cj w}.indicator (fun _ => (1 : ℝ)) b) := by
      intro b hb
      have hint_lhs : Integrable (fun a : ℝ =>
          (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
            (i.insertNth a (j₀.insertNth b w))) mu1 := by
        refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun a => ?_)
        · have hmeas_ins : Measurable (fun a : ℝ => (i.insertNth a (j₀.insertNth b w) : Space (m + 2))) :=
            (measurable_insertNth i).comp (measurable_id.prodMk measurable_const)
          exact (measurable_const.indicator (hEij_m.preimage hmeas_ins)).aestronglyMeasurable
        · by_cases h : (i.insertNth a (j₀.insertNth b w) : Space (m + 2)) ∈ escapeSet B i ∩ escapeSet B j <;>
            simp [h]
      have hint_rhs : Integrable (fun a : ℝ => ψ a b w) mu1 :=
        ((integrable_const (1 : ℝ)).indicator hmeas_a).mul_const _
      have h1 : (∫ a : ℝ, (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
            (i.insertNth a (j₀.insertNth b w)) ∂mu1) ≤ ∫ a : ℝ, ψ a b w ∂mu1 :=
        integral_mono_ae hint_lhs hint_rhs
          (ae_mu1_mem.mono fun a ha => hpt_le a b w (abs_le.mpr ha) hb)
      have h2 : (∫ a : ℝ, ψ a b w ∂mu1) =
          mu1.real {t : ℝ | 1 - |t| < ci w} *
            ({t : ℝ | 1 - |t| < cj w}.indicator (fun _ => (1 : ℝ)) b) := by
        dsimp only [ψ]
        rw [integral_mul_const, integral_indicator hmeas_a, setIntegral_const, smul_eq_mul, mul_one]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mu1_one_sub_abs_lt (hci_nn w))
        (indicator_nonneg (fun _ _ => zero_le_one) b))
    have hint_b_lhs : Integrable (fun b : ℝ =>
        ∫ a : ℝ, (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
          (i.insertNth a (j₀.insertNth b w)) ∂mu1) mu1 := by
      have hm_ab : Measurable (fun p : ℝ × ℝ =>
          (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
            (i.insertNth p.2 (j₀.insertNth p.1 w))) := by
        have hcomp : Measurable (fun p : ℝ × ℝ => (i.insertNth p.2 (j₀.insertNth p.1 w) : Space (m + 2))) :=
          (measurable_insertNth i).comp
            (measurable_snd.prodMk ((measurable_insertNth j₀).comp (measurable_fst.prodMk measurable_const)))
        exact measurable_const.indicator (hEij_m.preimage hcomp)
      have hint_ab : Integrable (fun p : ℝ × ℝ =>
          (escapeSet B i ∩ escapeSet B j).indicator (fun _ => (1 : ℝ))
            (i.insertNth p.2 (j₀.insertNth p.1 w))) (mu1.prod mu1) :=
        Integrable.of_bound hm_ab.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
          by_cases h : i.insertNth p.2 (j₀.insertNth p.1 w) ∈ escapeSet B i ∩ escapeSet B j <;> simp [h])
      exact hint_ab.integral_prod_left
    have hint_b_rhs : Integrable (fun b : ℝ =>
        ci w * ({t : ℝ | 1 - |t| < cj w}.indicator (fun _ => (1 : ℝ)) b)) mu1 :=
      ((integrable_const (1 : ℝ)).indicator hmeas_b).const_mul (ci w)
    have hstep := integral_mono_ae hint_b_lhs hint_b_rhs
      (ae_mu1_mem.mono fun b hb => hinner_le b (abs_le.mpr hb))
    rw [integral_const_mul, integral_indicator hmeas_b, setIntegral_const, smul_eq_mul, mul_one] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (mu1_one_sub_abs_lt (hcj_nn w)) (hci_nn w))
  -- Cauchy-Schwarz on ∫ w, ci w * cj w ∂(cubeProb m)
  have hsq_ci : (∫ w : Space m, (ci w) ^ 2 ∂(cubeProb m)) ≤
      4 * (|B i i| + offDiagNorm B i) ^ 2 := by
    have hpt : ∀ w : Space m, (ci w) ^ 2 ≤ 3 * (B i i) ^ 2 + 3 * (B i j) ^ 2 + 3 * (linForm ui w) ^ 2 := by
      intro w
      dsimp only [ci]
      have h1 : |B i i| ^ 2 = (B i i) ^ 2 := sq_abs _
      have h2 : |B i j| ^ 2 = (B i j) ^ 2 := sq_abs _
      have h3 : |linForm ui w| ^ 2 = (linForm ui w) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|B i i| - |B i j|), sq_nonneg (|B i i| - |linForm ui w|),
        sq_nonneg (|B i j| - |linForm ui w|)]
    have hle := integral_mono (integrable_of_continuous_cubeProb (hci_cont.pow 2))
      (integrable_of_continuous_cubeProb
        (show Continuous (fun w : Space m => (3 * (B i i) ^ 2 + 3 * (B i j) ^ 2) + 3 * (linForm ui w) ^ 2) by
          have := continuous_linForm ui; fun_prop))
      hpt
    have hint_3ui : Integrable (fun w : Space m => 3 * (linForm ui w) ^ 2) (cubeProb m) :=
      (integrable_of_continuous_cubeProb ((continuous_linForm ui).pow 2)).const_mul 3
    change (∫ w : Space m, (ci w) ^ 2 ∂(cubeProb m)) ≤ _ at hle
    rw [integral_add (integrable_const _) hint_3ui,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_linForm_sq ui] at hle
    have hui_le : sqNorm ui ≤ (offDiagNorm B i) ^ 2 := by
      rw [offDiagNorm_sq]
      unfold sqNorm ui
      let f : Fin m → Fin (m + 2) := fun r => i.succAbove (j₀.succAbove r)
      have hfinj : Function.Injective f := i.succAbove_right_injective.comp j₀.succAbove_right_injective
      have hsub : Finset.univ.image f ⊆ Finset.univ.erase i := by
        intro q hq
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_erase.mpr ⟨i.succAbove_ne _, Finset.mem_univ _⟩
      calc ∑ r : Fin m, (B i (f r)) ^ 2
          = ∑ q ∈ Finset.univ.image f, (B i q) ^ 2 :=
            (Finset.sum_image (f := fun q => (B i q) ^ 2) fun _ _ _ _ h => hfinj h).symm
        _ ≤ ∑ q ∈ Finset.univ.erase i, (B i q) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hBij_le : (B i j) ^ 2 ≤ (offDiagNorm B i) ^ 2 := by
      rw [offDiagNorm_sq]
      exact Finset.single_le_sum (fun q _ => sq_nonneg (B i q))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have habs_sq : |B i i| ^ 2 = (B i i) ^ 2 := sq_abs _
    nlinarith [offDiagNorm_nonneg B i, abs_nonneg (B i i)]
  have hsq_cj : (∫ w : Space m, (cj w) ^ 2 ∂(cubeProb m)) ≤
      4 * (|B j j| + offDiagNorm B j) ^ 2 := by
    have hpt : ∀ w : Space m, (cj w) ^ 2 ≤ 3 * (B j j) ^ 2 + 3 * (B j i) ^ 2 + 3 * (linForm uj w) ^ 2 := by
      intro w
      dsimp only [cj]
      have h1 : |B j j| ^ 2 = (B j j) ^ 2 := sq_abs _
      have h2 : |B j i| ^ 2 = (B j i) ^ 2 := sq_abs _
      have h3 : |linForm uj w| ^ 2 = (linForm uj w) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|B j j| - |B j i|), sq_nonneg (|B j j| - |linForm uj w|),
        sq_nonneg (|B j i| - |linForm uj w|)]
    have hle := integral_mono (integrable_of_continuous_cubeProb (hcj_cont.pow 2))
      (integrable_of_continuous_cubeProb
        (show Continuous (fun w : Space m => (3 * (B j j) ^ 2 + 3 * (B j i) ^ 2) + 3 * (linForm uj w) ^ 2) by
          have := continuous_linForm uj; fun_prop))
      hpt
    have hint_3uj : Integrable (fun w : Space m => 3 * (linForm uj w) ^ 2) (cubeProb m) :=
      (integrable_of_continuous_cubeProb ((continuous_linForm uj).pow 2)).const_mul 3
    change (∫ w : Space m, (cj w) ^ 2 ∂(cubeProb m)) ≤ _ at hle
    rw [integral_add (integrable_const _) hint_3uj,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_linForm_sq uj] at hle
    have huj_le : sqNorm uj ≤ (offDiagNorm B j) ^ 2 := by
      rw [offDiagNorm_sq]
      unfold sqNorm uj
      let f : Fin m → Fin (m + 2) := fun r => i.succAbove (j₀.succAbove r)
      have hfinj : Function.Injective f := i.succAbove_right_injective.comp j₀.succAbove_right_injective
      have hsub : Finset.univ.image f ⊆ Finset.univ.erase j := by
        intro q hq
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        rw [← hj₀]; intro h; exact j₀.succAbove_ne r (i.succAbove_right_injective h)
      calc ∑ r : Fin m, (B j (f r)) ^ 2
          = ∑ q ∈ Finset.univ.image f, (B j q) ^ 2 :=
            (Finset.sum_image (f := fun q => (B j q) ^ 2) fun _ _ _ _ h => hfinj h).symm
        _ ≤ ∑ q ∈ Finset.univ.erase j, (B j q) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have hBji_le : (B j i) ^ 2 ≤ (offDiagNorm B j) ^ 2 := by
      rw [offDiagNorm_sq]
      exact Finset.single_le_sum (fun q _ => sq_nonneg (B j q))
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
    have habs_sq : |B j j| ^ 2 = (B j j) ^ 2 := sq_abs _
    nlinarith [offDiagNorm_nonneg B j, abs_nonneg (B j j)]
  have hcs := sq_integral_mul_le (integrable_of_continuous_cubeProb (hci_cont.pow 2))
    (integrable_of_continuous_cubeProb (hcj_cont.pow 2))
    (integrable_of_continuous_cubeProb (hci_cont.mul hcj_cont))
  have hint_nn : 0 ≤ ∫ w : Space m, ci w * cj w ∂(cubeProb m) :=
    integral_nonneg fun w => mul_nonneg (hci_nn w) (hcj_nn w)
  have hr_nn : 0 ≤ 4 * (|B i i| + offDiagNorm B i) * (|B j j| + offDiagNorm B j) :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (offDiagNorm_nonneg B i)))
      (add_nonneg (abs_nonneg _) (offDiagNorm_nonneg B j))
  have hsq_le : (∫ w : Space m, ci w * cj w ∂(cubeProb m)) ^ 2 ≤
      (4 * (|B i i| + offDiagNorm B i) * (|B j j| + offDiagNorm B j)) ^ 2 := by
    have h1 : (∫ w : Space m, (ci w) ^ 2 ∂(cubeProb m)) * (∫ w : Space m, (cj w) ^ 2 ∂(cubeProb m)) ≤
        (4 * (|B i i| + offDiagNorm B i) ^ 2) * (4 * (|B j j| + offDiagNorm B j) ^ 2) :=
      mul_le_mul hsq_ci hsq_cj (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    linarith [hcs, h1, show (4 * (|B i i| + offDiagNorm B i) ^ 2) * (4 * (|B j j| + offDiagNorm B j) ^ 2) =
      (4 * (|B i i| + offDiagNorm B i) * (|B j j| + offDiagNorm B j)) ^ 2 by ring]
  have hint_le : (∫ w : Space m, ci w * cj w ∂(cubeProb m)) ≤
      4 * (|B i i| + offDiagNorm B i) * (|B j j| + offDiagNorm B j) := by nlinarith
  exact hprob_le_int.trans hint_le

private lemma escapeProb_ge_neg_part {n : ℕ} (hn : 1 ≤ n) {B : Mat n} (i : Fin n)
    (hi : |B i i| ≤ 1 / 4) :
    max 0 (B i i) ≤ 4 * (cubeProb n).real (escapeSet B i) := by
  rcases le_or_gt (B i i) 0 with hle | hpos
  · rw [max_eq_left hle]
    exact mul_nonneg (by norm_num) measureReal_nonneg
  · rw [max_eq_right hpos.le]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let v : Space m := fun k => B i (i.succAbove k)
    have hcoord : ∀ (a : ℝ) (y : Space m),
        ((1 + B) *ᵥ (i.insertNth a y)) i = (1 + B i i) * a + linForm v y := by
      intro a y
      simp only [Matrix.mulVec, dotProduct]
      rw [i.sum_univ_succAbove]
      have h1 : (1 + B) i i * (i.insertNth a y : Space (m + 1)) i = (1 + B i i) * a := by
        simp [Fin.insertNth_apply_same]
      have h2 : (∑ k : Fin m, (1 + B) i (i.succAbove k) * (i.insertNth a y : Space (m + 1)) (i.succAbove k)) =
          linForm v y := by
        unfold linForm
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : i ≠ i.succAbove k := (i.succAbove_ne k).symm
        simp [hne, Fin.insertNth_apply_succAbove, v]
      rw [h1, h2]
    have hprob_eq : (cubeProb (m + 1)).real (escapeSet B i) =
        ∫ y : Space m, (∫ a : ℝ, (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) ∂mu1)
          ∂(cubeProb m) := by
      rw [← integral_indicator_one (measurableSet_escapeSet B i), integral_split i]
      have hint : Integrable (fun p : ℝ × Space m =>
          (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth p.1 p.2))
          (mu1.prod (cubeProb m)) := by
        have h1 : Integrable ((escapeSet B i).indicator (fun _ => (1 : ℝ))) (cubeProb (m + 1)) :=
          (integrable_const (1 : ℝ)).indicator (measurableSet_escapeSet B i)
        have h2 := (measurePreserving_split i).symm.integrable_comp_of_integrable h1
        simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk] using h2
      exact integral_prod_symm _ hint
    set s : ℝ := B i i
    have hs_le : s ≤ 1 / 4 := (abs_le.mp hi).2
    have h1s_pos : 0 < 1 + s := by linarith
    set t₀ : ℝ := 1 / (1 + s)
    have ht₀_gt0 : 0 < t₀ := by positivity
    have ht₀_lt1 : t₀ < 1 := (div_lt_one h1s_pos).mpr (by linarith)
    have hinner_ge : ∀ y : Space m,
        s / 4 ≤ ∫ a : ℝ, (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) ∂mu1 := by
      intro y
      have hmeas_a : Measurable (fun a : ℝ => (i.insertNth a y : Space (m + 1))) :=
        (measurable_insertNth i).comp (measurable_id.prodMk measurable_const)
      have hint_a : Integrable (fun a : ℝ =>
          (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y)) mu1 :=
        Integrable.of_bound
          ((measurable_const.indicator ((measurableSet_escapeSet B i).preimage hmeas_a)).aestronglyMeasurable)
          1 (Eventually.of_forall fun a => by by_cases h : (i.insertNth a y : Space (m + 1)) ∈ escapeSet B i <;> simp [h])
      have hfrac_ge : s / 4 ≤ (1 - t₀) / 2 := by
        dsimp only [t₀]
        have heq : (1 - 1 / (1 + s)) / 2 = s / (2 * (1 + s)) := by field_simp [h1s_pos.ne']; ring
        rw [heq]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      rcases le_or_gt 0 (linForm v y) with hY | hY
      · have hsub : ∀ a : ℝ, (Ioc t₀ 1).indicator (fun _ => (1 : ℝ)) a ≤
            (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) := by
          intro a
          by_cases ha : a ∈ Ioc t₀ 1
          · rw [indicator_of_mem ha]
            have hmem : i.insertNth a y ∈ escapeSet B i := by
              rw [escapeSet, mem_ofPred_eq, hcoord]
              have h1 : 1 < (1 + s) * a := by
                have := mul_lt_mul_of_pos_left ha.1 h1s_pos
                have hcancel : (1 + s) * t₀ = 1 := mul_div_cancel₀ 1 h1s_pos.ne'
                linarith
              exact lt_of_lt_of_le (by linarith) (le_abs_self _)
            rw [indicator_of_mem hmem]
          · rw [indicator_of_notMem ha]
            exact indicator_nonneg (fun _ _ => zero_le_one) _
        have hle := integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc) hint_a hsub
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
          mu1_Ioc_eq (by linarith) ht₀_lt1.le] at hle
        linarith
      · have hsub : ∀ a : ℝ, (Ico (-1 : ℝ) (-t₀)).indicator (fun _ => (1 : ℝ)) a ≤
            (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) := by
          intro a
          by_cases ha : a ∈ Ico (-1 : ℝ) (-t₀)
          · rw [indicator_of_mem ha]
            have hmem : i.insertNth a y ∈ escapeSet B i := by
              rw [escapeSet, mem_ofPred_eq, hcoord]
              have h1 : (1 + s) * a < -1 := by
                have := mul_lt_mul_of_pos_left ha.2 h1s_pos
                have hcancel : (1 + s) * (-t₀) = -1 := by
                  dsimp only [t₀]; field_simp [h1s_pos.ne']
                linarith
              have hneg : (1 + s) * a + linForm v y < -1 := by linarith
              exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
            rw [indicator_of_mem hmem]
          · rw [indicator_of_notMem ha]
            exact indicator_nonneg (fun _ _ => zero_le_one) _
        have hle := integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ico) hint_a hsub
        rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
          mu1_Ico_eq (by linarith) (by linarith)] at hle
        linarith
    have hint_outer : Integrable (fun y : Space m =>
        ∫ a : ℝ, (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) ∂mu1) (cubeProb m) := by
      have h1 : Integrable ((escapeSet B i).indicator (fun _ => (1 : ℝ))) (cubeProb (m + 1)) :=
        (integrable_const (1 : ℝ)).indicator (measurableSet_escapeSet B i)
      have h2 := (measurePreserving_split i).symm.integrable_comp_of_integrable h1
      exact h2.integral_prod_right
    have hge := integral_mono (integrable_const (s / 4)) hint_outer hinner_ge
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, ← hprob_eq] at hge
    linarith

private lemma shear_row_bound {n : ℕ} (hn : 1 ≤ n) {B : Mat n} (i : Fin n)
    (hi : |B i i| ≤ 1 / 4) :
    let u : ℝ := max 0 (-B i i)
    let ni : ℝ := offDiagNorm B i
    (max 0 (ni - u)) ^ 2 ≤ 40 * ni * (cubeProb n).real (escapeSet B i) + 4 * ni ^ 5 := by
  intro u ni
  rcases le_or_gt ni u with hle | hlt
  · rw [max_eq_left (by linarith), zero_pow (by omega : 2 ≠ 0)]
    have hni : 0 ≤ ni := offDiagNorm_nonneg B i
    have hp : 0 ≤ (cubeProb n).real (escapeSet B i) := measureReal_nonneg
    positivity
  · rw [max_eq_right (by linarith)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let v : Space m := fun k => B i (i.succAbove k)
    have hsq_v : sqNorm v = ni ^ 2 := by
      rw [offDiagNorm_sq]
      unfold sqNorm v
      let f : Fin m → Fin (m + 1) := i.succAbove
      have hsub : Finset.univ.image f = Finset.univ.erase i := by
        ext q
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true, f]
        exact ⟨fun ⟨k, hk⟩ => hk ▸ i.succAbove_ne k, fun hq => Fin.exists_succAbove_eq hq⟩
      rw [← hsub, Finset.sum_image fun _ _ _ _ h => i.succAbove_right_injective h]
    have hni_eq : Real.sqrt (sqNorm v) = ni := by
      rw [hsq_v, Real.sqrt_sq (offDiagNorm_nonneg B i)]
    have hshear := shear_excess_lower v (le_max_left 0 (-B i i)) (hni_eq.symm ▸ hlt)
    rw [hni_eq] at hshear
    -- Pointwise bound: max 0 (|linForm v y| - u) ≤ 4 * p_i(y) + (linForm v y)^4
    have hcoord : ∀ (a : ℝ) (y : Space m),
        ((1 + B) *ᵥ (i.insertNth a y)) i = (1 + B i i) * a + linForm v y := by
      intro a y
      simp only [Matrix.mulVec, dotProduct]
      rw [i.sum_univ_succAbove]
      have h1 : (1 + B) i i * (i.insertNth a y : Space (m + 1)) i = (1 + B i i) * a := by
        simp [Fin.insertNth_apply_same]
      have h2 : (∑ k : Fin m, (1 + B) i (i.succAbove k) * (i.insertNth a y : Space (m + 1)) (i.succAbove k)) =
          linForm v y := by
        unfold linForm
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : i ≠ i.succAbove k := (i.succAbove_ne k).symm
        simp [hne, Fin.insertNth_apply_succAbove, v]
      rw [h1, h2]
    have hprob_eq : (cubeProb (m + 1)).real (escapeSet B i) =
        ∫ y : Space m, (∫ a : ℝ, (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) ∂mu1)
          ∂(cubeProb m) := by
      rw [← integral_indicator_one (measurableSet_escapeSet B i), integral_split i]
      have hint : Integrable (fun p : ℝ × Space m =>
          (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth p.1 p.2))
          (mu1.prod (cubeProb m)) := by
        have h1 : Integrable ((escapeSet B i).indicator (fun _ => (1 : ℝ))) (cubeProb (m + 1)) :=
          (integrable_const (1 : ℝ)).indicator (measurableSet_escapeSet B i)
        have h2 := (measurePreserving_split i).symm.integrable_comp_of_integrable h1
        simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk] using h2
      exact integral_prod_symm _ hint
    have hpt : ∀ y : Space m,
        max (0 : ℝ) (|linForm v y| - u) ≤
          4 * (∫ a : ℝ, (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) ∂mu1) +
            (linForm v y) ^ 4 := by
      intro y
      set Y : ℝ := linForm v y
      have hp_nn : 0 ≤ ∫ a : ℝ, (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) ∂mu1 :=
        integral_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
      rcases le_or_gt |Y| u with hYu | hYu
      · rw [max_eq_left (by linarith)]
        positivity
      · rw [max_eq_right (by linarith)]
        rcases le_or_gt |Y| 1 with hY1 | hY1
        · have h1B_lo : 3 / 4 ≤ 1 + B i i := by linarith [(abs_le.mp hi).1]
          have h1B_hi : 1 + B i i ≤ 5 / 4 := by linarith [(abs_le.mp hi).2]
          have h1B_pos : 0 < 1 + B i i := by linarith
          have hmeas_a : Measurable (fun a : ℝ => (i.insertNth a y : Space (m + 1))) :=
            (measurable_insertNth i).comp (measurable_id.prodMk measurable_const)
          have hint_a : Integrable (fun a : ℝ =>
              (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y)) mu1 :=
            Integrable.of_bound
              ((measurable_const.indicator ((measurableSet_escapeSet B i).preimage hmeas_a)).aestronglyMeasurable)
              1 (Eventually.of_forall fun a => by by_cases h : (i.insertNth a y : Space (m + 1)) ∈ escapeSet B i <;> simp [h])
          set t₀ : ℝ := (1 - |Y|) / (1 + B i i)
          have ht₀_nn : 0 ≤ t₀ := div_nonneg (by linarith) h1B_pos.le
          have hnegB_le : -B i i ≤ u := le_max_right 0 (-B i i)
          have ht₀_lt1 : t₀ < 1 := (div_lt_one h1B_pos).mpr (by linarith)
          have hgap_ge : (|Y| - u) / 4 ≤ (1 - t₀) / 2 := by
            have heq : (1 - t₀) / 2 = (|Y| + B i i) / (2 * (1 + B i i)) := by
              dsimp only [t₀]; field_simp [h1B_pos.ne']; ring
            rw [heq, div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          have hp_ge : (1 - t₀) / 2 ≤
              ∫ a : ℝ, (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) ∂mu1 := by
            rcases le_or_gt 0 Y with hY0 | hY0
            · have hsub : ∀ a : ℝ, (Ioc t₀ 1).indicator (fun _ => (1 : ℝ)) a ≤
                  (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) := by
                intro a
                by_cases ha : a ∈ Ioc t₀ 1
                · rw [indicator_of_mem ha]
                  have hmem : i.insertNth a y ∈ escapeSet B i := by
                    rw [escapeSet, mem_ofPred_eq, hcoord]
                    have h1 : 1 - Y < (1 + B i i) * a := by
                      have := mul_lt_mul_of_pos_left ha.1 h1B_pos
                      have hcancel : (1 + B i i) * t₀ = 1 - Y := by
                        dsimp only [t₀]; rw [abs_of_nonneg hY0]; exact mul_div_cancel₀ _ h1B_pos.ne'
                      linarith
                    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
                  rw [indicator_of_mem hmem]
                · rw [indicator_of_notMem ha]
                  exact indicator_nonneg (fun _ _ => zero_le_one) _
              have hle := integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc) hint_a hsub
              rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
                mu1_Ioc_eq (by linarith) ht₀_lt1.le] at hle
              exact hle
            · have hsub : ∀ a : ℝ, (Ico (-1 : ℝ) (-t₀)).indicator (fun _ => (1 : ℝ)) a ≤
                  (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) := by
                intro a
                by_cases ha : a ∈ Ico (-1 : ℝ) (-t₀)
                · rw [indicator_of_mem ha]
                  have hmem : i.insertNth a y ∈ escapeSet B i := by
                    rw [escapeSet, mem_ofPred_eq, hcoord]
                    have h1 : (1 + B i i) * a < -(1 + Y) := by
                      have := mul_lt_mul_of_pos_left ha.2 h1B_pos
                      have hcancel : (1 + B i i) * (-t₀) = -(1 + Y) := by
                        dsimp only [t₀]; rw [abs_of_neg hY0]; field_simp [h1B_pos.ne']; ring
                      linarith
                    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
                  rw [indicator_of_mem hmem]
                · rw [indicator_of_notMem ha]
                  exact indicator_nonneg (fun _ _ => zero_le_one) _
              have hle := integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ico) hint_a hsub
              rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
                mu1_Ico_eq (by linarith) (by linarith)] at hle
              linarith
          have hY4 : 0 ≤ Y ^ 4 := by positivity
          linarith
        · have hY4 : |Y| ≤ Y ^ 4 := by
            have h1 : |Y| ^ 2 = Y ^ 2 := sq_abs Y
            have h2a : |Y| ≤ |Y| ^ 2 := by nlinarith
            have h2b : |Y| ^ 2 ≤ |Y| ^ 4 := by nlinarith [sq_nonneg |Y|]
            have h3 : |Y| ^ 4 = Y ^ 4 := by
              calc |Y| ^ 4 = (|Y| ^ 2) ^ 2 := by ring
                _ = (Y ^ 2) ^ 2 := by rw [h1]
                _ = Y ^ 4 := by ring
            linarith
          have hu_nn : 0 ≤ u := le_max_left 0 (-B i i)
          linarith
    have hint_lhs : Integrable (fun y : Space m => max (0 : ℝ) (|linForm v y| - u)) (cubeProb m) :=
      integrable_of_continuous_cubeProb
        (continuous_const.max ((continuous_linForm v).abs.sub continuous_const))
    have hint_p : Integrable (fun y : Space m =>
        ∫ a : ℝ, (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) ∂mu1) (cubeProb m) := by
      have h1 : Integrable ((escapeSet B i).indicator (fun _ => (1 : ℝ))) (cubeProb (m + 1)) :=
        (integrable_const (1 : ℝ)).indicator (measurableSet_escapeSet B i)
      exact ((measurePreserving_split i).symm.integrable_comp_of_integrable h1).integral_prod_right
    have hint_4 : Integrable (fun y : Space m => (linForm v y) ^ 4) (cubeProb m) :=
      integrable_of_continuous_cubeProb ((continuous_linForm v).pow 4)
    have hint_rhs : Integrable (fun y : Space m =>
        4 * (∫ a : ℝ, (escapeSet B i).indicator (fun _ => (1 : ℝ)) (i.insertNth a y) ∂mu1) +
          (linForm v y) ^ 4) (cubeProb m) := (hint_p.const_mul 4).add hint_4
    have hint_le := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add (hint_p.const_mul 4) hint_4, integral_const_mul, ← hprob_eq] at hint_le
    have h4_le := integral_linForm_four_le v
    rw [hsq_v] at h4_le
    have hni_nn : 0 ≤ ni := offDiagNorm_nonneg B i
    have h10 : 10 * ni * (∫ y, max (0 : ℝ) (|linForm v y| - u) ∂(cubeProb m)) ≤
        10 * ni * (4 * (cubeProb (m + 1)).real (escapeSet B i) + (ni ^ 2) ^ 2 / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hni5 : 0 ≤ ni ^ 5 := pow_nonneg hni_nn 5
    nlinarith

private lemma exists_trunc_matrix {n : ℕ} (hn : 1 ≤ n) {B : Mat n}
    {a d C_row C_t : ℝ} (ha_nn : 0 ≤ a) (ha_le1 : a ≤ 1) (hd_nn : 0 ≤ d) (hd_le_a : d ≤ a)
    (hC_row : 0 ≤ C_row) (_hC_t : 0 ≤ C_t)
    (hrow : rowNormSum B ≤ C_row * a)
    (hdiag : ∀ i : Fin n, |B i i| ≤ 1 / 4)
    (hunion : (cubeProb n).real (⋃ i : Fin n, escapeSet B i) ≤ 2 * d)
    (htr : |(∑ i : Fin n, -B i i) - a| ≤ C_t * (d + a ^ 2)) :
    let u : Fin n → ℝ := fun i => max 0 (-B i i)
    ∃ B₀ : Mat n,
      frobSq (B - B₀) ≤
        ((8 + 64 * C_row ^ 2) ^ 2 * 2 + 80 * C_row + 4 * C_row ^ 5) * (a * d + a ^ 4) ∧
      frobSq (B₀ + B₀ᵀ) ≤ 6 * (∑ i : Fin n, u i) ^ 2 ∧
      |(∑ i : Fin n, u i) - a| ≤ (C_t + 8 + 64 * C_row ^ 2) * (d + a ^ 2) := by
  intro u
  let v : Fin n → ℝ := fun i => max 0 (B i i)
  let r : Fin n → ℝ := fun i => |B i i| + offDiagNorm B i
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_max_left _ _
  have hv_nn : ∀ i, 0 ≤ v i := fun i => le_max_left _ _
  have hr_sum : ∑ i : Fin n, r i ≤ 2 * C_row * a := by
    have h1 : ∀ i : Fin n, r i ≤ 2 * Real.sqrt (∑ j : Fin n, (B i j) ^ 2) := fun i => by
      dsimp only [r]; linarith [abs_diag_le_rowNorm B i, offDiagNorm_le_rowNorm B i]
    calc ∑ i : Fin n, r i
        ≤ ∑ i : Fin n, 2 * Real.sqrt (∑ j : Fin n, (B i j) ^ 2) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = 2 * rowNormSum B := by rw [← Finset.mul_sum]; rfl
      _ ≤ 2 * C_row * a := by linarith
  have hn_sum : ∑ i : Fin n, offDiagNorm B i ≤ C_row * a := by
    calc ∑ i : Fin n, offDiagNorm B i
        ≤ rowNormSum B := Finset.sum_le_sum fun i _ => offDiagNorm_le_rowNorm B i
      _ ≤ C_row * a := hrow
  -- Sum of escape probabilities ≤ 2 * d + 16 * C_row^2 * a^2
  have hsum_e : (∑ i : Fin n, (cubeProb n).real (escapeSet B i)) ≤
      2 * d + 16 * C_row ^ 2 * a ^ 2 := by
    have hinc := sum_measureReal_le_union_add_pairs (μ := cubeProb n) Finset.univ (escapeSet B)
      (fun i _ => measurableSet_escapeSet B i)
    have huni_eq : (⋃ i ∈ (Finset.univ : Finset (Fin n)), escapeSet B i) =
        ⋃ i : Fin n, escapeSet B i := by ext x; simp
    rw [huni_eq] at hinc
    have hpairs : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (cubeProb n).real (escapeSet B i ∩ escapeSet B j)) ≤ 16 * C_row ^ 2 * a ^ 2 := by
      calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (cubeProb n).real (escapeSet B i ∩ escapeSet B j)
          ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, 4 * r i * r j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
              escapePair_le (Finset.mem_erase.mp hj).1.symm (hdiag i) (hdiag j)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, 4 * r i * r j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.erase_subset i _) fun j _ _ => by
                dsimp only [r]
                exact mul_nonneg (mul_nonneg (by norm_num)
                  (add_nonneg (abs_nonneg _) (offDiagNorm_nonneg B i)))
                  (add_nonneg (abs_nonneg _) (offDiagNorm_nonneg B j))
        _ = 4 * (∑ i : Fin n, r i) ^ 2 := by
            have h1 : ∀ i, (∑ j : Fin n, 4 * r i * r j) = (4 * r i) * (∑ j : Fin n, r j) :=
              fun i => by rw [← Finset.mul_sum]
            simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ 4 * (2 * C_row * a) ^ 2 := by
            have hr0 : 0 ≤ ∑ i : Fin n, r i := Finset.sum_nonneg fun i _ =>
              add_nonneg (abs_nonneg _) (offDiagNorm_nonneg B i)
            nlinarith
        _ = 16 * C_row ^ 2 * a ^ 2 := by ring
    linarith
  -- ∑ v_i ≤ 8 * d + 64 * C_row^2 * a^2
  have hv_sum : ∑ i : Fin n, v i ≤ (8 + 64 * C_row ^ 2) * (d + a ^ 2) := by
    have h1 : ∑ i : Fin n, v i ≤ 4 * ∑ i : Fin n, (cubeProb n).real (escapeSet B i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => escapeProb_ge_neg_part hn i (hdiag i)
    nlinarith [sq_nonneg C_row, sq_nonneg a]
  -- |∑ u_i - a| ≤ (C_t + 8 + 64 * C_row^2) * (d + a^2)
  have hu_tr : |(∑ i : Fin n, u i) - a| ≤ (C_t + 8 + 64 * C_row ^ 2) * (d + a ^ 2) := by
    have hdiff : ∀ i : Fin n, u i - v i = -B i i := fun i => by
      dsimp only [u, v]
      rcases le_or_gt 0 (B i i) with h | h
      · rw [max_eq_left (by linarith), max_eq_right h]; ring
      · rw [max_eq_right (by linarith), max_eq_left h.le]; ring
    have hsum_eq : (∑ i : Fin n, u i) - a = ((∑ i : Fin n, -B i i) - a) + ∑ i : Fin n, v i := by
      have : ∑ i : Fin n, (u i - v i) = ∑ i : Fin n, -B i i := Finset.sum_congr rfl fun i _ => hdiff i
      rw [Finset.sum_sub_distrib] at this
      linarith
    rw [hsum_eq]
    have hv_sum_nn : 0 ≤ ∑ i : Fin n, v i := Finset.sum_nonneg fun i _ => hv_nn i
    calc |((∑ i : Fin n, -B i i) - a) + ∑ i : Fin n, v i|
        ≤ |(∑ i : Fin n, -B i i) - a| + |∑ i : Fin n, v i| := abs_add_le _ _
      _ = |(∑ i : Fin n, -B i i) - a| + ∑ i : Fin n, v i := by rw [abs_of_nonneg hv_sum_nn]
      _ ≤ (C_t + 8 + 64 * C_row ^ 2) * (d + a ^ 2) := by linarith
  -- Shear sum bound: ∑ (max 0 (ni - u_i))^2 ≤ (80 * C_row + 4 * C_row^5) * (a * d + a^4)
  have hshear_sum : (∑ i : Fin n, (max 0 (offDiagNorm B i - u i)) ^ 2) ≤
      (80 * C_row + 4 * C_row ^ 5) * (a * d + a ^ 4) := by
    have he_le : ∀ i : Fin n, (cubeProb n).real (escapeSet B i) ≤ 2 * d := fun i =>
      (measureReal_mono (subset_iUnion (escapeSet B) i)).trans hunion
    have hpt : ∀ i : Fin n, (max 0 (offDiagNorm B i - u i)) ^ 2 ≤
        80 * d * offDiagNorm B i + 4 * (offDiagNorm B i) ^ 5 := fun i => by
      have h1 := shear_row_bound hn i (hdiag i)
      have h2 : 40 * offDiagNorm B i * (cubeProb n).real (escapeSet B i) ≤
          40 * offDiagNorm B i * (2 * d) :=
        mul_le_mul_of_nonneg_left (he_le i) (mul_nonneg (by norm_num) (offDiagNorm_nonneg B i))
      linarith
    have hpow5 : (∑ i : Fin n, (offDiagNorm B i) ^ 5) ≤ (C_row * a) ^ 5 := by
      have hle_sum : ∀ i : Fin n, offDiagNorm B i ≤ ∑ j : Fin n, offDiagNorm B j := fun i =>
        Finset.single_le_sum (fun j _ => offDiagNorm_nonneg B j) (Finset.mem_univ i)
      have hS_nn : 0 ≤ ∑ j : Fin n, offDiagNorm B j :=
        Finset.sum_nonneg fun j _ => offDiagNorm_nonneg B j
      calc ∑ i : Fin n, (offDiagNorm B i) ^ 5
          = ∑ i : Fin n, offDiagNorm B i * (offDiagNorm B i) ^ 4 := by
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i : Fin n, offDiagNorm B i * (∑ j : Fin n, offDiagNorm B j) ^ 4 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (offDiagNorm_nonneg B i) (hle_sum i) 4) (offDiagNorm_nonneg B i)
        _ = (∑ j : Fin n, offDiagNorm B j) ^ 5 := by rw [← Finset.sum_mul]; ring
        _ ≤ (C_row * a) ^ 5 := pow_le_pow_left₀ hS_nn hn_sum 5
    have ha5_le : a ^ 5 ≤ a ^ 4 := by
      have h4 : 0 ≤ a ^ 4 := pow_nonneg ha_nn 4
      calc a ^ 5 = a ^ 4 * a := by ring
        _ ≤ a ^ 4 * 1 := mul_le_mul_of_nonneg_left ha_le1 h4
        _ = a ^ 4 := mul_one _
    calc ∑ i : Fin n, (max 0 (offDiagNorm B i - u i)) ^ 2
        ≤ ∑ i : Fin n, (80 * d * offDiagNorm B i + 4 * (offDiagNorm B i) ^ 5) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 80 * d * (∑ i : Fin n, offDiagNorm B i) + 4 * ∑ i : Fin n, (offDiagNorm B i) ^ 5 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 80 * d * (C_row * a) + 4 * (C_row * a) ^ 5 := by
          have := mul_le_mul_of_nonneg_left hn_sum (by linarith : 0 ≤ 80 * d)
          linarith
      _ = 80 * C_row * (a * d) + 4 * C_row ^ 5 * a ^ 5 := by ring
      _ ≤ 80 * C_row * (a * d) + 4 * C_row ^ 5 * a ^ 4 := by
          have : 0 ≤ 4 * C_row ^ 5 := by positivity
          nlinarith
      _ ≤ (80 * C_row + 4 * C_row ^ 5) * (a * d + a ^ 4) := by
          have : 0 ≤ C_row * (a * d) := by positivity
          have : 0 ≤ C_row * a ^ 4 := by positivity
          have : 0 ≤ C_row ^ 5 * (a * d) := by positivity
          nlinarith
  -- Construct B₀ by diagonal truncation -u_i and radial off-diagonal projection
  let lam : Fin n → ℝ := fun i => if offDiagNorm B i ≤ u i then 1 else u i / offDiagNorm B i
  let B₀ : Mat n := Matrix.of fun i j => if j = i then -u i else lam i * B i j
  have hdiff_frobSq : frobSq (B - B₀) ≤
      ((8 + 64 * C_row ^ 2) ^ 2 * 2 + 80 * C_row + 4 * C_row ^ 5) * (a * d + a ^ 4) := by
    have hrow_eq : ∀ i : Fin n,
        (∑ j : Fin n, ((B - B₀) i j) ^ 2) =
          (v i) ^ 2 + (max 0 (offDiagNorm B i - u i)) ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag_eq : ((B - B₀) i i) ^ 2 = (v i) ^ 2 := by
        simp only [Matrix.sub_apply, B₀, Matrix.of_apply, ↓reduceIte, sub_neg_eq_add]
        dsimp only [u, v]
        rcases le_or_gt 0 (B i i) with h | h
        · rw [max_eq_left (by linarith), max_eq_right h, add_zero]
        · rw [max_eq_right (by linarith), max_eq_left h.le]; ring
      have hoff_eq : (∑ j ∈ Finset.univ.erase i, ((B - B₀) i j) ^ 2) =
          (max 0 (offDiagNorm B i - u i)) ^ 2 := by
        have hterm : ∀ j ∈ Finset.univ.erase i,
            ((B - B₀) i j) ^ 2 = (1 - lam i) ^ 2 * (B i j) ^ 2 := fun j hj => by
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [Matrix.sub_apply, B₀, Matrix.of_apply, hne, ↓reduceIte]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← offDiagNorm_sq]
        dsimp only [lam]
        by_cases hle : offDiagNorm B i ≤ u i
        · simp [hle]
        · push Not at hle
          have hnot : ¬offDiagNorm B i ≤ u i := not_le.mpr hle
          simp only [hnot, ↓reduceIte, max_eq_right (by linarith : 0 ≤ offDiagNorm B i - u i)]
          have hpos : 0 < offDiagNorm B i := lt_of_le_of_lt (hu_nn i) hle
          field_simp [hpos.ne']
      rw [hdiag_eq, hoff_eq]
    have htot : frobSq (B - B₀) =
        (∑ i : Fin n, (v i) ^ 2) + ∑ i : Fin n, (max 0 (offDiagNorm B i - u i)) ^ 2 := by
      unfold frobSq
      simp_rw [hrow_eq, Finset.sum_add_distrib]
    rw [htot]
    have hv_sq : (∑ i : Fin n, (v i) ^ 2) ≤ (8 + 64 * C_row ^ 2) ^ 2 * 2 * (a * d + a ^ 4) := by
      have h1 := sum_sq_le_sq_sum_nonneg Finset.univ v (fun i _ => hv_nn i)
      have hv_nn_sum : 0 ≤ ∑ i : Fin n, v i := Finset.sum_nonneg fun i _ => hv_nn i
      have h2 : (∑ i : Fin n, v i) ^ 2 ≤ ((8 + 64 * C_row ^ 2) * (d + a ^ 2)) ^ 2 := by nlinarith
      have h3 : (d + a ^ 2) ^ 2 ≤ 2 * (a * d + a ^ 4) := by
        have hd2 : d ^ 2 ≤ a * d := by nlinarith
        nlinarith [sq_nonneg (d - a ^ 2)]
      calc ∑ i : Fin n, (v i) ^ 2 ≤ (∑ i : Fin n, v i) ^ 2 := h1
        _ ≤ (8 + 64 * C_row ^ 2) ^ 2 * (d + a ^ 2) ^ 2 := by linarith [show ((8 + 64 * C_row ^ 2) * (d + a ^ 2)) ^ 2 = (8 + 64 * C_row ^ 2) ^ 2 * (d + a ^ 2) ^ 2 by ring]
        _ ≤ (8 + 64 * C_row ^ 2) ^ 2 * (2 * (a * d + a ^ 4)) := by
            exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = (8 + 64 * C_row ^ 2) ^ 2 * 2 * (a * d + a ^ 4) := by ring
    linarith
  -- Bound frobSq (B₀ + B₀ᵀ) ≤ 6 * (∑ u_i)^2
  have hB₀_off_sq : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, (B₀ i j) ^ 2) ≤ (u i) ^ 2 := by
    intro i
    have hterm : ∀ j ∈ Finset.univ.erase i, (B₀ i j) ^ 2 = (lam i) ^ 2 * (B i j) ^ 2 := fun j hj => by
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [B₀, Matrix.of_apply, hne, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← offDiagNorm_sq]
    dsimp only [lam]
    by_cases hle : offDiagNorm B i ≤ u i
    · simp only [hle, ↓reduceIte, one_pow, one_mul]
      nlinarith [offDiagNorm_nonneg B i, hu_nn i]
    · push Not at hle
      have hnot : ¬offDiagNorm B i ≤ u i := not_le.mpr hle
      simp only [hnot, ↓reduceIte]
      have hpos : 0 < offDiagNorm B i := lt_of_le_of_lt (hu_nn i) hle
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')]
  have hB₀_entry : ∀ i j : Fin n, j ≠ i → |B₀ i j| ≤ u i := by
    intro i j hne
    have hsq : (B₀ i j) ^ 2 ≤ (u i) ^ 2 :=
      (Finset.single_le_sum (fun k _ => sq_nonneg (B₀ i k))
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)).trans (hB₀_off_sq i)
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (B₀ i j), hu_nn i]
  have hB₀_sym_sq : frobSq (B₀ + B₀ᵀ) ≤ 6 * (∑ i : Fin n, u i) ^ 2 := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, ((B₀ + B₀ᵀ) i j) ^ 2) =
          4 * (u i) ^ 2 +
            (∑ j ∈ Finset.univ.erase i, (B₀ i j) ^ 2) +
            (∑ j ∈ Finset.univ.erase i, (B₀ j i) ^ 2) +
            2 * (∑ j ∈ Finset.univ.erase i, B₀ i j * B₀ j i) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : ((B₀ + B₀ᵀ) i i) ^ 2 = 4 * (u i) ^ 2 := by
        simp only [Matrix.add_apply, Matrix.transpose_apply, B₀, Matrix.of_apply, ↓reduceIte]; ring
      have hoff : (∑ j ∈ Finset.univ.erase i, ((B₀ + B₀ᵀ) i j) ^ 2) =
          (∑ j ∈ Finset.univ.erase i, (B₀ i j) ^ 2) +
            (∑ j ∈ Finset.univ.erase i, (B₀ j i) ^ 2) +
            2 * (∑ j ∈ Finset.univ.erase i, B₀ i j * B₀ j i) := by
        have hpt : ∀ j ∈ Finset.univ.erase i,
            ((B₀ + B₀ᵀ) i j) ^ 2 = (B₀ i j) ^ 2 + (B₀ j i) ^ 2 + 2 * (B₀ i j * B₀ j i) := fun j _ => by
          simp only [Matrix.add_apply, Matrix.transpose_apply]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hdiag, hoff]; ring
    have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (B₀ j i) ^ 2) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (B₀ i j) ^ 2 := by
      have hrew : ∀ (g : Fin n → Fin n → ℝ),
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j) =
            ∑ i : Fin n, ∑ j : Fin n, if j ≠ i then g i j else 0 := fun g => by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [Finset.mem_erase]
      rw [hrew (fun i j => (B₀ j i) ^ 2), hrew (fun i j => (B₀ i j) ^ 2), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : i = j <;> simp [h, ne_comm]
    have hcross : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, B₀ i j * B₀ j i) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, u i * u j := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      calc B₀ i j * B₀ j i ≤ |B₀ i j * B₀ j i| := le_abs_self _
        _ = |B₀ i j| * |B₀ j i| := abs_mul _ _
        _ ≤ u i * u j := mul_le_mul (hB₀_entry i j hne) (hB₀_entry j i hne.symm)
            (abs_nonneg _) (hu_nn i)
    have hsum_u_sq : (∑ i : Fin n, (u i) ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, u i * u j =
        (∑ i : Fin n, u i) ^ 2 := by
      have hrow_u : ∀ i : Fin n,
          (u i) ^ 2 + ∑ j ∈ Finset.univ.erase i, u i * u j = ∑ j : Fin n, u i * u j := fun i => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      rw [← Finset.sum_add_distrib]
      simp_rw [hrow_u, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hcross_nn : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, u i * u j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hu_nn i) (hu_nn j)
    unfold frobSq
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hswap]
    have hoff_sum : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (B₀ i j) ^ 2 ≤ ∑ i : Fin n, (u i) ^ 2 :=
      Finset.sum_le_sum fun i _ => hB₀_off_sq i
    nlinarith
  exact ⟨B₀, hdiff_frobSq, hB₀_sym_sq, hu_tr⟩

/-! ### Section 6: Fourth Moment of Centered Cube Quadratic Forms and Covariance Recovery -/

private def quadForm {m : ℕ} (J : Mat m) (x : Space m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, J i j * x i * x j

private lemma continuous_quadForm {m : ℕ} (J : Mat m) : Continuous (quadForm J) := by
  unfold quadForm; fun_prop

private def diagQuad {m : ℕ} (c : Space m) (x : Space m) : ℝ :=
  ∑ i : Fin m, c i * (3 * (x i) ^ 2 - 1)

private lemma continuous_diagQuad {m : ℕ} (c : Space m) : Continuous (diagQuad c) := by
  unfold diagQuad; fun_prop

private lemma integral_mu1_score_zero :
    (∫ t : ℝ, (3 * t ^ 2 - 1) ∂mu1) = 0 := by
  rw [integral_sub (integrable_of_continuous_mu1 (by fun_prop)) (integrable_const (1 : ℝ)),
    integral_const_mul, integral_mu1_pow_two, integral_const, probReal_univ, smul_eq_mul]
  norm_num

private lemma integral_mu1_score_sq :
    (∫ t : ℝ, (3 * t ^ 2 - 1) ^ 2 ∂mu1) = 4 / 5 := by
  have hrew : (fun t : ℝ => (3 * t ^ 2 - 1) ^ 2) =
      fun t => (9 * t ^ 4 - 6 * t ^ 2) + 1 := by ext t; ring
  rw [hrew, integral_add (integrable_of_continuous_mu1 (by fun_prop)) (integrable_const (1 : ℝ)),
    integral_sub (integrable_of_continuous_mu1 (by fun_prop))
      (integrable_of_continuous_mu1 (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_mu1_pow_four, integral_mu1_pow_two,
    integral_const, probReal_univ, smul_eq_mul]
  norm_num

private lemma integral_mu1_score_four_le :
    (∫ t : ℝ, (3 * t ^ 2 - 1) ^ 4 ∂mu1) ≤ 16 := by
  have hle : (∫ t : ℝ, (3 * t ^ 2 - 1) ^ 4 ∂mu1) ≤ ∫ _ : ℝ, (16 : ℝ) ∂mu1 := by
    refine integral_mono_ae (integrable_of_continuous_mu1 (by fun_prop)) (integrable_const 16) ?_
    filter_upwards [ae_mu1_mem] with t ht
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
    have habs : (3 * t ^ 2 - 1) ^ 2 ≤ 4 := by nlinarith
    have h4 : ((3 * t ^ 2 - 1) ^ 2) ^ 2 ≤ 4 ^ 2 := by nlinarith [sq_nonneg (3 * t ^ 2 - 1)]
    linarith [show (3 * t ^ 2 - 1) ^ 4 = ((3 * t ^ 2 - 1) ^ 2) ^ 2 by ring]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact hle

private lemma diagQuad_insertNth_zero {n : ℕ} (c : Space (n + 1)) (t : ℝ) (y : Space n) :
    diagQuad c ((0 : Fin (n + 1)).insertNth t y) =
      c 0 * (3 * t ^ 2 - 1) + diagQuad (fun j => c j.succ) y := by
  unfold diagQuad
  rw [Fin.sum_univ_succ, Fin.insertNth_apply_same]
  rfl

private lemma integral_diagQuad_zero : ∀ {m : ℕ} (c : Space m),
    (∫ x, diagQuad c x ∂(cubeProb m)) = 0
  | 0, c => by simp [diagQuad]
  | n + 1, c => by
    let c' : Space n := fun j => c j.succ
    rw [integral_split (0 : Fin (n + 1))]
    have hrew : (fun p : ℝ × Space n => diagQuad c ((0 : Fin (n + 1)).insertNth p.1 p.2)) =
        fun p => (c 0 * (3 * p.1 ^ 2 - 1)) * (1 : ℝ) + (1 : ℝ) * diagQuad c' p.2 := by
      ext p; rw [diagQuad_insertNth_zero]; ring
    have hi1 : Integrable (fun p : ℝ × Space n => (c 0 * (3 * p.1 ^ 2 - 1)) * (1 : ℝ))
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => c 0 * (3 * t ^ 2 - 1)) (by fun_prop)).mul_prod
        (integrable_const 1)
    have hi2 : Integrable (fun p : ℝ × Space n => (1 : ℝ) * diagQuad c' p.2)
        (mu1.prod (cubeProb n)) :=
      (integrable_const 1).mul_prod (integrable_of_continuous_cubeProb (continuous_diagQuad c'))
    rw [hrew, integral_add hi1 hi2,
      integral_prod_mul (fun t : ℝ => c 0 * (3 * t ^ 2 - 1)) (fun _ : Space n => (1 : ℝ)),
      integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (diagQuad c'),
      integral_const_mul, integral_mu1_score_zero, mul_zero, zero_mul,
      integral_diagQuad_zero c', mul_zero, add_zero]

private lemma integral_diagQuad_sq : ∀ {m : ℕ} (c : Space m),
    (∫ x, (diagQuad c x) ^ 2 ∂(cubeProb m)) = (4 / 5 : ℝ) * sqNorm c
  | 0, c => by
    have h0 : (fun x : Space 0 => (diagQuad c x) ^ 2) = fun _ => 0 := by ext x; simp [diagQuad]
    rw [h0, integral_zero]; simp [sqNorm]
  | n + 1, c => by
    let c' : Space n := fun j => c j.succ
    rw [integral_split (0 : Fin (n + 1)), sqNorm_succ]
    have hrew : (fun p : ℝ × Space n => (diagQuad c ((0 : Fin (n + 1)).insertNth p.1 p.2)) ^ 2) =
        fun p => (((c 0) ^ 2 * (3 * p.1 ^ 2 - 1) ^ 2) * (1 : ℝ) +
          (2 * c 0 * (3 * p.1 ^ 2 - 1)) * diagQuad c' p.2) +
          (1 : ℝ) * (diagQuad c' p.2) ^ 2 := by
      ext p; rw [diagQuad_insertNth_zero]; ring
    have hi1 : Integrable (fun p : ℝ × Space n => ((c 0) ^ 2 * (3 * p.1 ^ 2 - 1) ^ 2) * (1 : ℝ))
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => (c 0) ^ 2 * (3 * t ^ 2 - 1) ^ 2) (by fun_prop)).mul_prod
        (integrable_const 1)
    have hi2 : Integrable (fun p : ℝ × Space n => (2 * c 0 * (3 * p.1 ^ 2 - 1)) * diagQuad c' p.2)
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => 2 * c 0 * (3 * t ^ 2 - 1)) (by fun_prop)).mul_prod
        (integrable_of_continuous_cubeProb (continuous_diagQuad c'))
    have hi3 : Integrable (fun p : ℝ × Space n => (1 : ℝ) * (diagQuad c' p.2) ^ 2)
        (mu1.prod (cubeProb n)) :=
      (integrable_const 1).mul_prod
        (integrable_of_continuous_cubeProb ((continuous_diagQuad c').pow 2))
    have hi12 : Integrable (fun p : ℝ × Space n =>
        ((c 0) ^ 2 * (3 * p.1 ^ 2 - 1) ^ 2) * (1 : ℝ) +
          (2 * c 0 * (3 * p.1 ^ 2 - 1)) * diagQuad c' p.2) (mu1.prod (cubeProb n)) := hi1.add hi2
    rw [hrew, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_prod_mul (fun t : ℝ => (c 0) ^ 2 * (3 * t ^ 2 - 1) ^ 2) (fun _ : Space n => (1 : ℝ)),
      integral_prod_mul (fun t : ℝ => 2 * c 0 * (3 * t ^ 2 - 1)) (diagQuad c'),
      integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y => (diagQuad c' y) ^ 2),
      integral_const_mul, integral_mu1_score_sq,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_mu1_score_zero, mul_zero, zero_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_diagQuad_sq c']
    ring

private lemma integral_diagQuad_four_le : ∀ {m : ℕ} (c : Space m),
    (∫ x, (diagQuad c x) ^ 4 ∂(cubeProb m)) ≤ 16 * (sqNorm c) ^ 2
  | 0, c => by
    have h0 : (fun x : Space 0 => (diagQuad c x) ^ 4) = fun _ => 0 := by ext x; simp [diagQuad]
    rw [h0, integral_zero]; simp [sqNorm]
  | n + 1, c => by
    let c' : Space n := fun j => c j.succ
    rw [integral_split (0 : Fin (n + 1)), sqNorm_succ]
    have hrew : (fun p : ℝ × Space n => (diagQuad c ((0 : Fin (n + 1)).insertNth p.1 p.2)) ^ 4) =
        fun p =>
          (((((c 0) ^ 4 * (3 * p.1 ^ 2 - 1) ^ 4) * (1 : ℝ) +
            (4 * (c 0) ^ 3 * (3 * p.1 ^ 2 - 1) ^ 3) * diagQuad c' p.2) +
            (6 * (c 0) ^ 2 * (3 * p.1 ^ 2 - 1) ^ 2) * (diagQuad c' p.2) ^ 2) +
            (4 * c 0 * (3 * p.1 ^ 2 - 1)) * (diagQuad c' p.2) ^ 3) +
            (1 : ℝ) * (diagQuad c' p.2) ^ 4 := by
      ext p; rw [diagQuad_insertNth_zero]; ring
    have hi1 : Integrable (fun p : ℝ × Space n => ((c 0) ^ 4 * (3 * p.1 ^ 2 - 1) ^ 4) * (1 : ℝ))
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => (c 0) ^ 4 * (3 * t ^ 2 - 1) ^ 4) (by fun_prop)).mul_prod
        (integrable_const 1)
    have hi2 : Integrable (fun p : ℝ × Space n => (4 * (c 0) ^ 3 * (3 * p.1 ^ 2 - 1) ^ 3) * diagQuad c' p.2)
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => 4 * (c 0) ^ 3 * (3 * t ^ 2 - 1) ^ 3) (by fun_prop)).mul_prod
        (integrable_of_continuous_cubeProb (continuous_diagQuad c'))
    have hi3 : Integrable (fun p : ℝ × Space n => (6 * (c 0) ^ 2 * (3 * p.1 ^ 2 - 1) ^ 2) * (diagQuad c' p.2) ^ 2)
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => 6 * (c 0) ^ 2 * (3 * t ^ 2 - 1) ^ 2) (by fun_prop)).mul_prod
        (integrable_of_continuous_cubeProb ((continuous_diagQuad c').pow 2))
    have hi4 : Integrable (fun p : ℝ × Space n => (4 * c 0 * (3 * p.1 ^ 2 - 1)) * (diagQuad c' p.2) ^ 3)
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => 4 * c 0 * (3 * t ^ 2 - 1)) (by fun_prop)).mul_prod
        (integrable_of_continuous_cubeProb ((continuous_diagQuad c').pow 3))
    have hi5 : Integrable (fun p : ℝ × Space n => (1 : ℝ) * (diagQuad c' p.2) ^ 4)
        (mu1.prod (cubeProb n)) :=
      (integrable_const 1).mul_prod
        (integrable_of_continuous_cubeProb ((continuous_diagQuad c').pow 4))
    have hi12 : Integrable (fun p : ℝ × Space n =>
        ((c 0) ^ 4 * (3 * p.1 ^ 2 - 1) ^ 4) * (1 : ℝ) +
          (4 * (c 0) ^ 3 * (3 * p.1 ^ 2 - 1) ^ 3) * diagQuad c' p.2) (mu1.prod (cubeProb n)) := hi1.add hi2
    have hi123 : Integrable (fun p : ℝ × Space n =>
        (((c 0) ^ 4 * (3 * p.1 ^ 2 - 1) ^ 4) * (1 : ℝ) +
          (4 * (c 0) ^ 3 * (3 * p.1 ^ 2 - 1) ^ 3) * diagQuad c' p.2) +
          (6 * (c 0) ^ 2 * (3 * p.1 ^ 2 - 1) ^ 2) * (diagQuad c' p.2) ^ 2) (mu1.prod (cubeProb n)) :=
      hi12.add hi3
    have hi1234 : Integrable (fun p : ℝ × Space n =>
        ((((c 0) ^ 4 * (3 * p.1 ^ 2 - 1) ^ 4) * (1 : ℝ) +
          (4 * (c 0) ^ 3 * (3 * p.1 ^ 2 - 1) ^ 3) * diagQuad c' p.2) +
          (6 * (c 0) ^ 2 * (3 * p.1 ^ 2 - 1) ^ 2) * (diagQuad c' p.2) ^ 2) +
          (4 * c 0 * (3 * p.1 ^ 2 - 1)) * (diagQuad c' p.2) ^ 3) (mu1.prod (cubeProb n)) :=
      hi123.add hi4
    rw [hrew, integral_add hi1234 hi5,
      integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_prod_mul (fun t : ℝ => (c 0) ^ 4 * (3 * t ^ 2 - 1) ^ 4) (fun _ : Space n => (1 : ℝ)),
      integral_prod_mul (fun t : ℝ => 4 * (c 0) ^ 3 * (3 * t ^ 2 - 1) ^ 3) (diagQuad c'),
      integral_prod_mul (fun t : ℝ => 6 * (c 0) ^ 2 * (3 * t ^ 2 - 1) ^ 2) (fun y => (diagQuad c' y) ^ 2),
      integral_prod_mul (fun t : ℝ => 4 * c 0 * (3 * t ^ 2 - 1)) (fun y => (diagQuad c' y) ^ 3),
      integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y => (diagQuad c' y) ^ 4),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_diagQuad_zero c', mul_zero,
      integral_mu1_score_zero, mul_zero, zero_mul,
      integral_mu1_score_sq, integral_diagQuad_sq c',
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h4_mu1 := integral_mu1_score_four_le
    have h4_ih := integral_diagQuad_four_le c'
    have hsq_nn : 0 ≤ sqNorm c' := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (c 0), sq_nonneg ((c 0) ^ 2)]

private lemma integral_hollowQuad_four_le : ∀ {m : ℕ} (A : Mat m),
    Aᵀ = A → (∀ i : Fin m, A i i = 0) →
    (∫ x, (quadForm A x) ^ 4 ∂(cubeProb m)) ≤ 4 * (frobSq A) ^ 2
  | 0, A, _, _ => by
    have h0 : (fun x : Space 0 => (quadForm A x) ^ 4) = fun _ => 0 := by ext x; simp [quadForm]
    rw [h0, integral_zero]; simp [frobSq]
  | n + 1, A, hAsymm, hAdiag => by
    let v : Space n := fun k => A 0 k.succ
    let A' : Mat n := Matrix.of fun j k => A j.succ k.succ
    have hA'_symm : A'ᵀ = A' := by
      ext j k
      have h := congrFun (congrFun hAsymm j.succ) k.succ
      simpa [A', Matrix.transpose_apply] using h
    have hA'_diag : ∀ j : Fin n, A' j j = 0 := fun j => hAdiag j.succ
    have hA_col0 : ∀ k : Fin n, A k.succ 0 = v k := fun k => by
      have h := congrFun (congrFun hAsymm 0) k.succ
      simpa [v, Matrix.transpose_apply] using h
    have hfrob_split : frobSq A = 2 * sqNorm v + frobSq A' := by
      unfold frobSq sqNorm
      rw [Fin.sum_univ_succ]
      have hrow0 : (∑ j : Fin (n + 1), (A 0 j) ^ 2) = ∑ k : Fin n, (v k) ^ 2 := by
        rw [Fin.sum_univ_succ, hAdiag 0, zero_pow (by omega : 2 ≠ 0), zero_add]
      have hrest : (∑ i : Fin n, ∑ j : Fin (n + 1), (A i.succ j) ^ 2) =
          (∑ k : Fin n, (v k) ^ 2) + ∑ i : Fin n, ∑ j : Fin n, (A' i j) ^ 2 := by
        have hpt : ∀ i : Fin n, (∑ j : Fin (n + 1), (A i.succ j) ^ 2) =
            (v i) ^ 2 + ∑ j : Fin n, (A' i j) ^ 2 := fun i => by
          rw [Fin.sum_univ_succ, hA_col0 i]; rfl
        simp_rw [hpt, Finset.sum_add_distrib]
      rw [hrow0, hrest]; ring
    have hquad_split : ∀ (t : ℝ) (y : Space n),
        quadForm A ((0 : Fin (n + 1)).insertNth t y) = 2 * t * linForm v y + quadForm A' y := by
      intro t y
      have h0 : ((0 : Fin (n + 1)).insertNth t y : Space (n + 1)) 0 = t := by
        simp [Fin.insertNth_apply_same]
      have hs : ∀ k : Fin n, ((0 : Fin (n + 1)).insertNth t y : Space (n + 1)) k.succ = y k :=
        fun _ => rfl
      unfold quadForm linForm
      rw [Fin.sum_univ_succ]
      have hrow0 : (∑ j : Fin (n + 1), A 0 j * ((0 : Fin (n + 1)).insertNth t y : Space (n + 1)) 0 *
          ((0 : Fin (n + 1)).insertNth t y : Space (n + 1)) j) = t * ∑ k : Fin n, v k * y k := by
        rw [Fin.sum_univ_succ, hAdiag 0, zero_mul, zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h0, hs k]; dsimp only [v]; ring
      have hrest : (∑ i : Fin n, ∑ j : Fin (n + 1),
          A i.succ j * ((0 : Fin (n + 1)).insertNth t y : Space (n + 1)) i.succ *
            ((0 : Fin (n + 1)).insertNth t y : Space (n + 1)) j) =
          (t * ∑ k : Fin n, v k * y k) + ∑ i : Fin n, ∑ j : Fin n, A' i j * y i * y j := by
        have hpt : ∀ i : Fin n, (∑ j : Fin (n + 1),
            A i.succ j * ((0 : Fin (n + 1)).insertNth t y : Space (n + 1)) i.succ *
              ((0 : Fin (n + 1)).insertNth t y : Space (n + 1)) j) =
            t * (v i * y i) + ∑ j : Fin n, A' i j * y i * y j := fun i => by
          rw [Fin.sum_univ_succ, hA_col0 i, h0, hs i]
          congr 1; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hrow0, hrest]; ring
    rw [integral_split (0 : Fin (n + 1))]
    have hrew : (fun p : ℝ × Space n => (quadForm A ((0 : Fin (n + 1)).insertNth p.1 p.2)) ^ 4) =
        fun p =>
          ((((16 * p.1 ^ 4) * (linForm v p.2) ^ 4 +
            (32 * p.1 ^ 3) * ((linForm v p.2) ^ 3 * quadForm A' p.2)) +
            (24 * p.1 ^ 2) * ((linForm v p.2) ^ 2 * (quadForm A' p.2) ^ 2)) +
            (8 * p.1) * (linForm v p.2 * (quadForm A' p.2) ^ 3)) +
            (1 : ℝ) * (quadForm A' p.2) ^ 4 := by
      ext p; rw [hquad_split]; ring
    have hL_cont : Continuous (linForm v) := continuous_linForm v
    have hQ_cont : Continuous (quadForm A') := continuous_quadForm A'
    have hi1 : Integrable (fun p : ℝ × Space n => (16 * p.1 ^ 4) * (linForm v p.2) ^ 4)
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => 16 * t ^ 4) (by fun_prop)).mul_prod
        (integrable_of_continuous_cubeProb (hL_cont.pow 4))
    have hi2 : Integrable (fun p : ℝ × Space n => (32 * p.1 ^ 3) * ((linForm v p.2) ^ 3 * quadForm A' p.2))
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => 32 * t ^ 3) (by fun_prop)).mul_prod
        (integrable_of_continuous_cubeProb ((hL_cont.pow 3).mul hQ_cont))
    have hi3 : Integrable (fun p : ℝ × Space n => (24 * p.1 ^ 2) * ((linForm v p.2) ^ 2 * (quadForm A' p.2) ^ 2))
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => 24 * t ^ 2) (by fun_prop)).mul_prod
        (integrable_of_continuous_cubeProb ((hL_cont.pow 2).mul (hQ_cont.pow 2)))
    have hi4 : Integrable (fun p : ℝ × Space n => (8 * p.1) * (linForm v p.2 * (quadForm A' p.2) ^ 3))
        (mu1.prod (cubeProb n)) :=
      (integrable_of_continuous_mu1 (f := fun t : ℝ => 8 * t) (by fun_prop)).mul_prod
        (integrable_of_continuous_cubeProb (hL_cont.mul (hQ_cont.pow 3)))
    have hi5 : Integrable (fun p : ℝ × Space n => (1 : ℝ) * (quadForm A' p.2) ^ 4)
        (mu1.prod (cubeProb n)) :=
      (integrable_const 1).mul_prod (integrable_of_continuous_cubeProb (hQ_cont.pow 4))
    have hi12 : Integrable (fun p : ℝ × Space n =>
        (16 * p.1 ^ 4) * (linForm v p.2) ^ 4 +
          (32 * p.1 ^ 3) * ((linForm v p.2) ^ 3 * quadForm A' p.2)) (mu1.prod (cubeProb n)) :=
      hi1.add hi2
    have hi123 : Integrable (fun p : ℝ × Space n =>
        ((16 * p.1 ^ 4) * (linForm v p.2) ^ 4 +
          (32 * p.1 ^ 3) * ((linForm v p.2) ^ 3 * quadForm A' p.2)) +
          (24 * p.1 ^ 2) * ((linForm v p.2) ^ 2 * (quadForm A' p.2) ^ 2)) (mu1.prod (cubeProb n)) :=
      hi12.add hi3
    have hi1234 : Integrable (fun p : ℝ × Space n =>
        (((16 * p.1 ^ 4) * (linForm v p.2) ^ 4 +
          (32 * p.1 ^ 3) * ((linForm v p.2) ^ 3 * quadForm A' p.2)) +
          (24 * p.1 ^ 2) * ((linForm v p.2) ^ 2 * (quadForm A' p.2) ^ 2)) +
          (8 * p.1) * (linForm v p.2 * (quadForm A' p.2) ^ 3)) (mu1.prod (cubeProb n)) :=
      hi123.add hi4
    rw [hrew, integral_add hi1234 hi5,
      integral_add hi123 hi4, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_prod_mul (fun t : ℝ => 16 * t ^ 4) (fun y => (linForm v y) ^ 4),
      integral_prod_mul (fun t : ℝ => 32 * t ^ 3) (fun y => (linForm v y) ^ 3 * quadForm A' y),
      integral_prod_mul (fun t : ℝ => 24 * t ^ 2) (fun y => (linForm v y) ^ 2 * (quadForm A' y) ^ 2),
      integral_prod_mul (fun t : ℝ => 8 * t) (fun y => linForm v y * (quadForm A' y) ^ 3),
      integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun y => (quadForm A' y) ^ 4),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_mu1_pow_four, integral_mu1_pow_three, integral_mu1_pow_two,
      show (∫ t : ℝ, t ∂mu1) = 0 by simpa using integral_mu1_pow_one,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hL4 : (∫ y : Space n, (linForm v y) ^ 4 ∂(cubeProb n)) ≤ (sqNorm v) ^ 2 / 3 :=
      integral_linForm_four_le v
    have hQ4 : (∫ y : Space n, (quadForm A' y) ^ 4 ∂(cubeProb n)) ≤ 4 * (frobSq A') ^ 2 :=
      integral_hollowQuad_four_le A' hA'_symm hA'_diag
    have hcs := sq_integral_mul_le
      (f := fun y => (linForm v y) ^ 2) (g := fun y => (quadForm A' y) ^ 2)
      (integrable_of_continuous_cubeProb (by fun_prop))
      (integrable_of_continuous_cubeProb (by fun_prop))
      (integrable_of_continuous_cubeProb ((hL_cont.pow 2).mul (hQ_cont.pow 2)))
    have hpow4_L : (fun y : Space n => ((linForm v y) ^ 2) ^ 2) = fun y => (linForm v y) ^ 4 := by
      ext y; ring
    have hpow4_Q : (fun y : Space n => ((quadForm A' y) ^ 2) ^ 2) = fun y => (quadForm A' y) ^ 4 := by
      ext y; ring
    rw [hpow4_L, hpow4_Q] at hcs
    have hr_nn : 0 ≤ sqNorm v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs_nn : 0 ≤ frobSq A' := frobSq_nonneg A'
    have hL4_nn : 0 ≤ ∫ y : Space n, (linForm v y) ^ 4 ∂(cubeProb n) :=
      integral_nonneg fun _ => by positivity
    have hQ4_nn : 0 ≤ ∫ y : Space n, (quadForm A' y) ^ 4 ∂(cubeProb n) :=
      integral_nonneg fun _ => by positivity
    have hcross_sq : (∫ y : Space n, (linForm v y) ^ 2 * (quadForm A' y) ^ 2 ∂(cubeProb n)) ^ 2 ≤
        (2 * sqNorm v * frobSq A') ^ 2 := by
      have hmul := mul_le_mul hL4 hQ4 hQ4_nn (by positivity)
      nlinarith
    have hcross : (∫ y : Space n, (linForm v y) ^ 2 * (quadForm A' y) ^ 2 ∂(cubeProb n)) ≤
        2 * sqNorm v * frobSq A' := by
      nlinarith [mul_nonneg hr_nn hs_nn]
    rw [hfrob_split]
    nlinarith [sq_nonneg (sqNorm v), sq_nonneg (frobSq A')]

private lemma add_pow_four_le (u v : ℝ) : (u + v) ^ 4 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
  have h1 : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have h2 : ((u + v) ^ 2) ^ 2 ≤ (2 * u ^ 2 + 2 * v ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]
  have h3 : (2 * u ^ 2 + 2 * v ^ 2) ^ 2 ≤ 8 * u ^ 4 + 8 * v ^ 4 := by
    nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
  linarith [show (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 by ring]

private lemma integral_centeredQuad_four_le {m : ℕ} {J : Mat m} (hJ : Jᵀ = J) :
    (∫ x, (3 * quadForm J x - J.trace) ^ 4 ∂(cubeProb m)) ≤ 3000 * (frobSq J) ^ 2 := by
  let c : Space m := fun i => J i i
  let A : Mat m := Matrix.of fun i j => if i = j then 0 else J i j
  have hAsymm : Aᵀ = A := by
    ext i j
    have h := congrFun (congrFun hJ i) j
    by_cases hij : i = j
    · subst hij; simp [A]
    · simp only [A, Matrix.transpose_apply, Matrix.of_apply, hij, ne_comm.mp hij, ↓reduceIte]
      simpa [Matrix.transpose_apply] using h
  have hAdiag : ∀ i : Fin m, A i i = 0 := fun i => by simp [A]
  have hsplit : ∀ x : Space m, 3 * quadForm J x - J.trace = diagQuad c x + 3 * quadForm A x := by
    intro x
    unfold quadForm diagQuad
    rw [Matrix.trace]
    have hrew : (∑ i : Fin m, ∑ j : Fin m, J i j * x i * x j) =
        (∑ i : Fin m, c i * (x i) ^ 2) + ∑ i : Fin m, ∑ j : Fin m, A i j * x i * x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (s := Finset.univ) (f := fun j => A i j * x i * x j) (Finset.mem_univ i),
        hAdiag i, zero_mul, zero_mul, zero_add]
      congr 1
      · simp [c, sq]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [A, hne]
    rw [hrew]
    have hdiag_rew : (∑ i : Fin m, c i * (3 * (x i) ^ 2 - 1)) =
        3 * (∑ i : Fin m, c i * (x i) ^ 2) - ∑ i : Fin m, J.diag i := by
      simp only [mul_sub, Finset.sum_sub_distrib, Matrix.diag_apply, c]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiag_rew]; ring
  have hc_sq : sqNorm c ≤ frobSq J := by
    unfold sqNorm frobSq c
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg (J i j)) (Finset.mem_univ i)
  have hA_sq : frobSq A ≤ frobSq J := by
    unfold frobSq
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : i = j <;> simp [A, h, sq_nonneg]
  have hpt : ∀ x : Space m,
      (3 * quadForm J x - J.trace) ^ 4 ≤ 8 * (diagQuad c x) ^ 4 + 648 * (quadForm A x) ^ 4 := by
    intro x
    rw [hsplit x]
    have h1 := add_pow_four_le (diagQuad c x) (3 * quadForm A x)
    linarith [show 8 * (3 * quadForm A x) ^ 4 = 648 * (quadForm A x) ^ 4 by ring]
  have hi_lhs : Integrable (fun x : Space m => (3 * quadForm J x - J.trace) ^ 4) (cubeProb m) :=
    integrable_of_continuous_cubeProb (((continuous_const.mul (continuous_quadForm J)).sub continuous_const).pow 4)
  have hi_D : Integrable (fun x : Space m => 8 * (diagQuad c x) ^ 4) (cubeProb m) :=
    (integrable_of_continuous_cubeProb ((continuous_diagQuad c).pow 4)).const_mul 8
  have hi_A : Integrable (fun x : Space m => 648 * (quadForm A x) ^ 4) (cubeProb m) :=
    (integrable_of_continuous_cubeProb ((continuous_quadForm A).pow 4)).const_mul 648
  have hle := integral_mono hi_lhs (hi_D.add hi_A) hpt
  change (∫ x : Space m, (3 * quadForm J x - J.trace) ^ 4 ∂(cubeProb m)) ≤
      ∫ x : Space m, (8 * (diagQuad c x) ^ 4 + 648 * (quadForm A x) ^ 4) ∂(cubeProb m) at hle
  rw [integral_add hi_D hi_A, integral_const_mul, integral_const_mul] at hle
  have hD4 := integral_diagQuad_four_le c
  have hA4 := integral_hollowQuad_four_le A hAsymm hAdiag
  have hc_nn : 0 ≤ sqNorm c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA_nn : 0 ≤ frobSq A := frobSq_nonneg A
  have hJ_nn : 0 ≤ frobSq J := frobSq_nonneg J
  have hc2 : (sqNorm c) ^ 2 ≤ (frobSq J) ^ 2 := by nlinarith
  have hA2 : (frobSq A) ^ 2 ≤ (frobSq J) ^ 2 := by nlinarith
  nlinarith

private lemma cov_image_cube_eq {n : ℕ} (M₁ : Frame n) :
    let B : Mat n := LinearMap.toMatrix' M₁.toLinearMap - 1
    (3 : ℝ) • cov (unif (M₁ '' cube n)) = (1 + B) * (1 + B)ᵀ := by
  intro B
  have hunif : unif (M₁ '' cube n) = fun x => |M₁.det.val|⁻¹ * unif (cube n) (M₁.symm x) := by
    ext x; exact unif_image_frame M₁ (cube n) x
  have hm : ∀ i j : Fin n, Integrable (fun x : Space n => x i * x j * unif (cube n) x) := fun i j =>
    integrable_mul_unif (Witnesses.cube_symmBody n).toConvexBody (by fun_prop)
  have h1B : (1 : Mat n) + B = LinearMap.toMatrix' M₁.toLinearMap := by dsimp only [B]; abel
  rw [hunif, linear_cov M₁ (unif (cube n)) hm, cov_cube n, ← h1B,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
    one_smul, Matrix.mul_one]

private lemma trace_mul_three_cov {n : ℕ} {K : Set (Space n)} (hK : ConvexBody K)
    {J : Mat n} (hJ : Jᵀ = J) :
    (J * ((3 : ℝ) • cov (unif K))).trace = ∫ x, (3 * quadForm J x) * unif K x := by
  have hint_ij : ∀ i j : Fin n, Integrable (fun x : Space n => (3 * J i j * x i * x j) * unif K x) :=
    fun i j => integrable_mul_unif hK (by fun_prop)
  have htr : (J * ((3 : ℝ) • cov (unif K))).trace =
      ∑ i : Fin n, ∑ j : Fin n, ∫ x, (3 * J i j * x i * x j) * unif K x := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hji : J j i = J i j := by
      have := congrFun (congrFun hJ i) j; simpa [Matrix.transpose_apply] using this
    simp only [Matrix.smul_apply, smul_eq_mul, cov, Matrix.of_apply]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; ring
  rw [htr]
  have hsum_int : ∀ i : Fin n,
      (∑ j : Fin n, ∫ x, (3 * J i j * x i * x j) * unif K x) =
        ∫ x, (∑ j : Fin n, (3 * J i j * x i * x j) * unif K x) := fun i =>
    (integral_finset_sum_local Finset.univ (fun j _ => hint_ij i j)).symm
  simp_rw [hsum_int]
  rw [← integral_finset_sum_local Finset.univ (fun i _ =>
    integrable_finset_sum_local Finset.univ (fun j _ => hint_ij i j))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  unfold quadForm
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma integral_quad_fourth_image_cube_le {n : ℕ} (M₁ : Frame n)
    {J : Mat n} (hJ_symm : Jᵀ = J)
    (hfB : frob (LinearMap.toMatrix' M₁.toLinearMap - 1) ≤ 1 / 4) :
    (∫ x, (3 * quadForm J x - J.trace) ^ 4 * unif (M₁ '' cube n) x) ≤
      400000 * (frobSq J) ^ 2 := by
  set B : Mat n := LinearMap.toMatrix' M₁.toLinearMap - 1
  change frob B ≤ 1 / 4 at hfB
  let q : Space n → ℝ := fun x => 3 * quadForm J x - J.trace
  have hq_cont : Continuous q :=
    (continuous_const.mul (continuous_quadForm J)).sub continuous_const
  have hchg : (∫ x, (q x) ^ 4 * unif (M₁ '' cube n) x) = ∫ y, (q (M₁ y)) ^ 4 ∂(cubeProb n) := by
    have hrew : (fun x => (q x) ^ 4 * unif (M₁ '' cube n) x) =
        fun x => |M₁.det.val|⁻¹ * ((q (M₁ (M₁.symm x))) ^ 4 * unif (cube n) (M₁.symm x)) := by
      ext x; rw [unif_image_frame M₁ (cube n) x, M₁.apply_symm_apply]; ring
    rw [hrew, integral_const_mul,
      integral_comp_symm M₁ (fun y => (q (M₁ y)) ^ 4 * unif (cube n) y),
      ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr M₁.det.ne_zero), one_mul,
      integral_mul_unif_cube]
  change (∫ x, (q x) ^ 4 * unif (M₁ '' cube n) x) ≤ 400000 * (frobSq J) ^ 2
  rw [hchg]
  let A₁ : Mat n := 1 + B
  let J' : Mat n := A₁ᵀ * J * A₁
  have hJ'_symm : J'ᵀ = J' := by
    dsimp only [J']
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJ_symm,
      Matrix.mul_assoc]
  have hq_comp : ∀ y : Space n, q (M₁ y) = (3 * quadForm J' y - J'.trace) + (J'.trace - J.trace) := by
    intro y
    have hMy : M₁ y = A₁ *ᵥ y := frame_apply_eq_one_add_mulVec M₁ y
    have hquad_eq : quadForm J (A₁ *ᵥ y) = quadForm J' y := by
      unfold quadForm
      have hdot : ∀ (C : Mat n) (z : Space n),
          (∑ i : Fin n, ∑ j : Fin n, C i j * z i * z j) = z ⬝ᵥ (C *ᵥ z) := fun C z => by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hdot J (A₁ *ᵥ y), hdot J' y]
      dsimp only [J']
      calc (A₁ *ᵥ y) ⬝ᵥ (J *ᵥ (A₁ *ᵥ y))
          = (y ᵥ* A₁ᵀ) ⬝ᵥ (J *ᵥ (A₁ *ᵥ y)) := by rw [Matrix.vecMul_transpose]
        _ = y ⬝ᵥ (A₁ᵀ *ᵥ (J *ᵥ (A₁ *ᵥ y))) := (Matrix.dotProduct_mulVec y A₁ᵀ _).symm
        _ = y ⬝ᵥ ((A₁ᵀ * J * A₁) *ᵥ y) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    dsimp only [q]; rw [hMy, hquad_eq]; ring
  have hexp_J' : J' = J + Bᵀ * J + J * B + Bᵀ * J * B := by
    dsimp only [J', A₁]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_mul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply]; ring
  have hfJ' : frob J' ≤ 2 * frob J := by
    rw [hexp_J']
    have h1 := frob_add_le (J + Bᵀ * J + J * B) (Bᵀ * J * B)
    have h2 := frob_add_le (J + Bᵀ * J) (J * B)
    have h3 := frob_add_le J (Bᵀ * J)
    have h4 := frob_mul_le Bᵀ J
    have h5 := frob_mul_le J B
    have h6 := (frob_mul_le (Bᵀ * J) B).trans (mul_le_mul_of_nonneg_right h4 (frob_nonneg B))
    rw [frob_transpose] at h4 h6
    have hB2 : frob B * frob B ≤ 1 / 16 := by nlinarith only [hfB, frob_nonneg B]
    have h6' : frob B * frob J * frob B ≤ (1 / 16 : ℝ) * frob J := by
      have : frob B * frob J * frob B = (frob B * frob B) * frob J := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hB2 (frob_nonneg J)
    nlinarith only [h1, h2, h3, h4, h5, h6, h6', hfB, frob_nonneg J, frob_nonneg B]
  have hc0_le : |J'.trace - J.trace| ≤ frob J := by
    have hexp : J' - J = Bᵀ * J + J * B + Bᵀ * J * B := by
      rw [hexp_J']; ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
    have htr_eq : J'.trace - J.trace = ((B + Bᵀ + B * Bᵀ) * J).trace := by
      rw [← Matrix.trace_sub, hexp, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_mul_comm J B, Matrix.trace_mul_comm (Bᵀ * J) B, ← Matrix.mul_assoc,
        Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
      ring
    rw [htr_eq]
    have hfE : frob (B + Bᵀ + B * Bᵀ) ≤ 1 := by
      have h1 := frob_add_le (B + Bᵀ) (B * Bᵀ)
      have h2 := frob_add_le B Bᵀ
      have h3 := frob_mul_le B Bᵀ
      rw [frob_transpose] at h2 h3
      nlinarith [frob_nonneg B]
    have htr_le := abs_trace_mul_le (B + Bᵀ + B * Bᵀ) J
    nlinarith [frob_nonneg J]
  have hpt4 : ∀ y : Space n,
      (q (M₁ y)) ^ 4 ≤ 8 * (3 * quadForm J' y - J'.trace) ^ 4 + 8 * (J'.trace - J.trace) ^ 4 := by
    intro y; rw [hq_comp y]; exact add_pow_four_le _ _
  have hi_lhs : Integrable (fun y : Space n => (q (M₁ y)) ^ 4) (cubeProb n) :=
    integrable_of_continuous_cubeProb
      ((hq_cont.comp M₁.toLinearMap.continuous_of_finiteDimensional).pow 4)
  have hi_r1 : Integrable (fun y : Space n => 8 * (3 * quadForm J' y - J'.trace) ^ 4) (cubeProb n) :=
    (integrable_of_continuous_cubeProb
      (((continuous_const.mul (continuous_quadForm J')).sub continuous_const).pow 4)).const_mul 8
  have hi_r2 : Integrable (fun _ : Space n => 8 * (J'.trace - J.trace) ^ 4) (cubeProb n) :=
    integrable_const _
  have hle := integral_mono hi_lhs (hi_r1.add hi_r2) hpt4
  change (∫ y : Space n, (q (M₁ y)) ^ 4 ∂(cubeProb n)) ≤
    ∫ y : Space n, (8 * (3 * quadForm J' y - J'.trace) ^ 4 + 8 * (J'.trace - J.trace) ^ 4) ∂(cubeProb n) at hle
  rw [integral_add hi_r1 hi_r2, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hle
  have hJ'4 := integral_centeredQuad_four_le hJ'_symm
  have hfJ'_sq : frobSq J' ≤ 4 * frobSq J := by
    rw [← frob_sq, ← frob_sq]; nlinarith [frob_nonneg J', frob_nonneg J]
  have hfJ'_sq2 : (frobSq J') ^ 2 ≤ 16 * (frobSq J) ^ 2 := by
    nlinarith [frobSq_nonneg J', frobSq_nonneg J]
  have hc0_4 : (J'.trace - J.trace) ^ 4 ≤ (frobSq J) ^ 2 := by
    have hsq : (J'.trace - J.trace) ^ 2 ≤ frobSq J := by
      rw [← sq_abs, ← frob_sq]; nlinarith [abs_nonneg (J'.trace - J.trace), frob_nonneg J]
    have h4 : ((J'.trace - J.trace) ^ 2) ^ 2 ≤ (frobSq J) ^ 2 := by
      nlinarith [sq_nonneg (J'.trace - J.trace), frobSq_nonneg J]
    linarith [show (J'.trace - J.trace) ^ 4 = ((J'.trace - J.trace) ^ 2) ^ 2 by ring]
  nlinarith [sq_nonneg (frobSq J)]

private lemma cov_diff_frob_le {n : ℕ} {K : Set (Space n)} (hK : SymmBody K) (hsub : K ⊆ cube n)
    (M₁ : Frame n) {d : ℝ} (hd_nn : 0 ≤ d)
    (hp_half : 1 / 2 ≤ volFrac K)
    (hfB : frob (LinearMap.toMatrix' M₁.toLinearMap - 1) ≤ 1 / 4)
    (htv : tv (unif K) (unif (M₁ '' cube n)) ≤ 2 * d) :
    let B : Mat n := LinearMap.toMatrix' M₁.toLinearMap - 1
    let M : Mat n := (3 : ℝ) • cov (unif K)
    let M_P : Mat n := (1 + B) * (1 + B)ᵀ
    frob (M - M_P) ≤ 100 * d ^ ((3 : ℝ) / 4) := by
  intro B M M_P
  set P : Set (Space n) := M₁ '' cube n
  have hP : ConvexBody P := convexBody_image_frame M₁
  have hMP_eq : M_P = (3 : ℝ) • cov (unif P) := (cov_image_cube_eq M₁).symm
  set J : Mat n := M - M_P
  have hJ_symm : Jᵀ = J := by
    have hM_symm : Mᵀ = M := by
      ext i j; simp only [M, Matrix.transpose_apply, Matrix.smul_apply, cov, Matrix.of_apply]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hMP_symm : M_Pᵀ = M_P := by
      dsimp only [M_P]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    ext i j
    have h1 := congrFun (congrFun hM_symm i) j
    have h2 := congrFun (congrFun hMP_symm i) j
    simp only [J, Matrix.transpose_sub, Matrix.sub_apply]
    simpa [Matrix.transpose_apply] using congrArg₂ (· - ·) h1 h2
  rcases eq_or_lt_of_le (frob_nonneg J) with hf0 | hf_pos
  · rw [← hf0]; positivity
  let q : Space n → ℝ := fun x => 3 * quadForm J x - J.trace
  have hq_cont : Continuous q :=
    (continuous_const.mul (continuous_quadForm J)).sub continuous_const
  let w : Space n → ℝ := fun x => |unif K x - unif P x|
  have hw_nn : ∀ x, 0 ≤ w x := fun x => abs_nonneg _
  have hunifK_m : Measurable (unif K) :=
    measurable_const.indicator hK.compact.isClosed.measurableSet
  have hunifP_m : Measurable (unif P) :=
    measurable_const.indicator hP.compact.isClosed.measurableSet
  have hw_m : Measurable w := continuous_abs.measurable.comp (hunifK_m.sub hunifP_m)
  have hw_le_sum : ∀ x, w x ≤ unif K x + unif P x := fun x => by
    have hK0 : 0 ≤ unif K x := by
      by_cases hx : x ∈ K <;> simp [unif, hx, inv_nonneg.mpr hK.vol_pos.le]
    have hP0 : 0 ≤ unif P x := by
      by_cases hx : x ∈ P <;> simp [unif, hx, inv_nonneg.mpr hP.vol_pos.le]
    dsimp only [w]
    exact (abs_sub (unif K x) (unif P x)).trans (by rw [abs_of_nonneg hK0, abs_of_nonneg hP0])
  have hint_g_w : ∀ {g : Space n → ℝ}, Continuous g → (∀ x, 0 ≤ g x) →
      Integrable (fun x => g x * w x) := fun {g} hg hg0 => by
    have hdom : Integrable (fun x => g x * unif K x + g x * unif P x) :=
      (integrable_mul_unif hK.toConvexBody hg).add (integrable_mul_unif hP hg)
    refine Integrable.mono' hdom (hg.measurable.mul hw_m).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg0 x) (hw_nn x))]
    have := mul_le_mul_of_nonneg_left (hw_le_sum x) (hg0 x)
    linarith
  have hw_int_le : (∫ x, w x) ≤ 4 * d := by
    have htv_eq : tv (unif K) (unif P) = (∫ x, w x) / 2 := rfl
    linarith
  -- Step 1: frobSq J ≤ ∫ x, |q x| * w x
  have hunif_mass : ∀ {L : Set (Space n)}, ConvexBody L → (∫ x, unif L x) = 1 := fun hL => by
    rw [unif, integral_indicator hL.compact.isClosed.measurableSet, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hL.vol_pos.ne'
  have hfrobSq_eq : frobSq J = ∫ x, q x * (unif K x - unif P x) := by
    have htr : frobSq J = (J * M).trace - (J * M_P).trace := by
      rw [← trace_mul_self_of_symm hJ_symm]
      change (J * (M - M_P)).trace = _
      rw [Matrix.mul_sub, Matrix.trace_sub]
    rw [htr, hMP_eq, trace_mul_three_cov hK.toConvexBody hJ_symm, trace_mul_three_cov hP hJ_symm]
    have h1 : (∫ x, (3 * quadForm J x) * unif K x) - (∫ x, (3 * quadForm J x) * unif P x) =
        (∫ x, q x * unif K x) - (∫ x, q x * unif P x) := by
      have hK_sub : (∫ x, q x * unif K x) = (∫ x, (3 * quadForm J x) * unif K x) - J.trace := by
        have hrew : (fun x => q x * unif K x) =
            fun x => (3 * quadForm J x) * unif K x - J.trace * unif K x := by
          ext x; dsimp only [q]; ring
        rw [hrew, integral_sub (integrable_mul_unif hK.toConvexBody (by have := continuous_quadForm J; fun_prop))
          (integrable_mul_unif hK.toConvexBody continuous_const), integral_const_mul,
          hunif_mass hK.toConvexBody, mul_one]
      have hP_sub : (∫ x, q x * unif P x) = (∫ x, (3 * quadForm J x) * unif P x) - J.trace := by
        have hrew : (fun x => q x * unif P x) =
            fun x => (3 * quadForm J x) * unif P x - J.trace * unif P x := by
          ext x; dsimp only [q]; ring
        rw [hrew, integral_sub (integrable_mul_unif hP (by have := continuous_quadForm J; fun_prop))
          (integrable_mul_unif hP continuous_const), integral_const_mul, hunif_mass hP, mul_one]
      linarith
    rw [h1, ← integral_sub (integrable_mul_unif hK.toConvexBody hq_cont)
      (integrable_mul_unif hP hq_cont)]
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hfrobSq_le_L1 : frobSq J ≤ ∫ x, |q x| * w x := by
    rw [hfrobSq_eq]
    have hi1 : Integrable (fun x => q x * (unif K x - unif P x)) := by
      have hrew : (fun x => q x * (unif K x - unif P x)) = fun x => q x * unif K x - q x * unif P x := by
        ext x; ring
      rw [hrew]
      exact (integrable_mul_unif hK.toConvexBody hq_cont).sub (integrable_mul_unif hP hq_cont)
    refine integral_mono hi1 (hint_g_w hq_cont.abs (fun _ => abs_nonneg _)) fun x => ?_
    calc q x * (unif K x - unif P x) ≤ |q x * (unif K x - unif P x)| := le_abs_self _
      _ = |q x| * w x := abs_mul _ _
  -- Step 2: Two Cauchy-Schwarz inequalities give (∫ |q| w)^4 ≤ (∫ q^4 w) * (∫ w)^3
  have hq2_cont : Continuous (fun x => (q x) ^ 2) := hq_cont.pow 2
  have hq4_cont : Continuous (fun x => (q x) ^ 4) := hq_cont.pow 4
  have hcs1 := sq_integral_mul_le (μ := volume)
    (f := fun x => |q x| * Real.sqrt (w x)) (g := fun x => Real.sqrt (w x))
    (by simpa [mul_pow, sq_abs, Real.sq_sqrt (hw_nn _)] using hint_g_w hq2_cont (fun _ => sq_nonneg _))
    (by simpa [Real.sq_sqrt (hw_nn _)] using hint_g_w continuous_const (fun _ => zero_le_one))
    (by
      have hrew : (fun x => |q x| * Real.sqrt (w x) * Real.sqrt (w x)) = fun x => |q x| * w x := by
        ext x; rw [mul_assoc, Real.mul_self_sqrt (hw_nn x)]
      rw [hrew]; exact hint_g_w hq_cont.abs (fun _ => abs_nonneg _))
  have hcs2 := sq_integral_mul_le (μ := volume)
    (f := fun x => (q x) ^ 2 * Real.sqrt (w x)) (g := fun x => Real.sqrt (w x))
    (by
      have hrew : (fun x => ((q x) ^ 2 * Real.sqrt (w x)) ^ 2) = fun x => (q x) ^ 4 * w x := by
        ext x; rw [mul_pow, Real.sq_sqrt (hw_nn x)]; ring
      rw [hrew]; exact hint_g_w hq4_cont (fun _ => by positivity))
    (by simpa [Real.sq_sqrt (hw_nn _)] using hint_g_w continuous_const (fun _ => zero_le_one))
    (by
      have hrew : (fun x => (q x) ^ 2 * Real.sqrt (w x) * Real.sqrt (w x)) = fun x => (q x) ^ 2 * w x := by
        ext x; rw [mul_assoc, Real.mul_self_sqrt (hw_nn x)]
      rw [hrew]; exact hint_g_w hq2_cont (fun _ => sq_nonneg _))
  have hcs1' : (∫ x, |q x| * w x) ^ 2 ≤ (∫ x, (q x) ^ 2 * w x) * (∫ x, w x) := by
    simpa only [mul_assoc, Real.mul_self_sqrt (hw_nn _), mul_pow, sq_abs, Real.sq_sqrt (hw_nn _)]
      using hcs1
  have hcs2' : (∫ x, (q x) ^ 2 * w x) ^ 2 ≤ (∫ x, (q x) ^ 4 * w x) * (∫ x, w x) := by
    have hrew1 : (fun x => ((q x) ^ 2 * Real.sqrt (w x)) ^ 2) = fun x => (q x) ^ 4 * w x := by
      ext x; rw [mul_pow, Real.sq_sqrt (hw_nn x)]; ring
    have hrew2 : (fun x => (q x) ^ 2 * Real.sqrt (w x) * Real.sqrt (w x)) = fun x => (q x) ^ 2 * w x := by
      ext x; rw [mul_assoc, Real.mul_self_sqrt (hw_nn x)]
    have hrew3 : (fun x => (Real.sqrt (w x)) ^ 2) = w := by ext x; exact Real.sq_sqrt (hw_nn x)
    rw [hrew1, hrew2, hrew3] at hcs2
    exact hcs2
  -- Step 3: Bound ∫ q^4 * w ≤ 410000 * (frobSq J)^2
  have hq4_K : (∫ x, (q x) ^ 4 * unif K x) ≤ 6000 * (frobSq J) ^ 2 := by
    have hpt : ∀ x : Space n, (q x) ^ 4 * unif K x ≤ 2 * ((q x) ^ 4 * unif (cube n) x) := by
      intro x
      have hq4_nn : 0 ≤ (q x) ^ 4 := by positivity
      have hunif_le : unif K x ≤ 2 * unif (cube n) x := by
        by_cases hx : x ∈ K
        · rw [unif, indicator_of_mem hx, unif, indicator_of_mem (hsub hx), Witnesses.vol_cube]
          have hvol_ge : (2 : ℝ) ^ n / 2 ≤ vol K := by
            unfold volFrac at hp_half
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            have := (le_div_iff₀ h2pos).mp hp_half
            linarith
          have hvol_pos : 0 < vol K := hK.vol_pos
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hvol_pos h2pos]
          linarith
        · rw [unif, indicator_of_notMem hx]
          by_cases hxQ : x ∈ cube n <;> simp [unif, hxQ, Witnesses.vol_cube]
      nlinarith
    have hle := integral_mono (integrable_mul_unif hK.toConvexBody hq4_cont)
      ((integrable_mul_unif (Witnesses.cube_symmBody n).toConvexBody hq4_cont).const_mul 2) hpt
    rw [integral_const_mul, integral_mul_unif_cube] at hle
    linarith [integral_centeredQuad_four_le hJ_symm]
  have hq4_P : (∫ x, (q x) ^ 4 * unif P x) ≤ 400000 * (frobSq J) ^ 2 :=
    integral_quad_fourth_image_cube_le M₁ hJ_symm hfB
  have hq4_w : (∫ x, (q x) ^ 4 * w x) ≤ 410000 * (frobSq J) ^ 2 := by
    have hiK : Integrable (fun x => (q x) ^ 4 * unif K x) := integrable_mul_unif hK.toConvexBody hq4_cont
    have hiP : Integrable (fun x => (q x) ^ 4 * unif P x) := integrable_mul_unif hP hq4_cont
    have hle := integral_mono (hint_g_w hq4_cont (fun _ => by positivity)) (hiK.add hiP) (fun x => by
      show (q x) ^ 4 * w x ≤ (q x) ^ 4 * unif K x + (q x) ^ 4 * unif P x
      have := mul_le_mul_of_nonneg_left (hw_le_sum x) (show (0 : ℝ) ≤ (q x) ^ 4 by positivity)
      linarith)
    change (∫ x, (q x) ^ 4 * w x) ≤ ∫ x, ((q x) ^ 4 * unif K x + (q x) ^ 4 * unif P x) at hle
    rw [integral_add hiK hiP] at hle
    linarith [sq_nonneg (frobSq J)]
  -- Step 4: Combine into (frob J)^8 ≤ (100 * d^(3/4))^4 * (frob J)^4
  have hw_nn_int : 0 ≤ ∫ x, w x := integral_nonneg hw_nn
  have hq2_nn_int : 0 ≤ ∫ x, (q x) ^ 2 * w x := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw_nn x)
  have hq1_nn_int : 0 ≤ ∫ x, |q x| * w x := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (hw_nn x)
  have hpow4 : (frobSq J) ^ 4 ≤ (∫ x, (q x) ^ 4 * w x) * (∫ x, w x) ^ 3 := by
    have h1 : (frobSq J) ^ 2 ≤ (∫ x, |q x| * w x) ^ 2 := by nlinarith [frobSq_nonneg J]
    have h2 : (frobSq J) ^ 2 ≤ (∫ x, (q x) ^ 2 * w x) * (∫ x, w x) := h1.trans hcs1'
    have h3 : ((frobSq J) ^ 2) ^ 2 ≤ ((∫ x, (q x) ^ 2 * w x) * (∫ x, w x)) ^ 2 := by
      nlinarith [sq_nonneg (frobSq J), mul_nonneg hq2_nn_int hw_nn_int]
    have h4 : ((∫ x, (q x) ^ 2 * w x) * (∫ x, w x)) ^ 2 ≤
        ((∫ x, (q x) ^ 4 * w x) * (∫ x, w x)) * (∫ x, w x) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hcs2' (sq_nonneg _)
    have heq1 : (frobSq J) ^ 4 = ((frobSq J) ^ 2) ^ 2 := by ring
    have heq2 : ((∫ x, (q x) ^ 4 * w x) * (∫ x, w x)) * (∫ x, w x) ^ 2 =
        (∫ x, (q x) ^ 4 * w x) * (∫ x, w x) ^ 3 := by ring
    linarith
  have hw3 : (∫ x, w x) ^ 3 ≤ 64 * d ^ 3 := by
    have h1 : (∫ x, w x) ^ 3 ≤ (4 * d) ^ 3 := pow_le_pow_left₀ hw_nn_int hw_int_le 3
    linarith [show (4 * d) ^ 3 = 64 * d ^ 3 by ring]
  have hbound8 : (frob J) ^ 8 ≤ (100 * d ^ ((3 : ℝ) / 4)) ^ 4 * (frob J) ^ 4 := by
    have hrew8 : (frobSq J) ^ 4 = (frob J) ^ 8 := by rw [← frob_sq J]; ring
    have hrew4 : (frobSq J) ^ 2 = (frob J) ^ 4 := by rw [← frob_sq J]; ring
    have hrhs_pow : (100 * d ^ ((3 : ℝ) / 4)) ^ 4 = 100000000 * d ^ 3 := by
      rw [mul_pow, show (100 : ℝ) ^ 4 = 100000000 by norm_num,
        ← Real.rpow_natCast (d ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hd_nn]
      norm_num
    rw [← hrew8, hrhs_pow, ← hrew4]
    have hmul := mul_le_mul hq4_w hw3 (pow_nonneg hw_nn_int 3) (by positivity)
    have h26 : 410000 * (frobSq J) ^ 2 * (64 * d ^ 3) ≤ 100000000 * d ^ 3 * (frobSq J) ^ 2 := by
      have : 0 ≤ d ^ 3 * (frobSq J) ^ 2 := mul_nonneg (pow_nonneg hd_nn 3) (sq_nonneg _)
      nlinarith
    linarith
  have hbound4 : (frob J) ^ 4 ≤ (100 * d ^ ((3 : ℝ) / 4)) ^ 4 := by
    have heq8 : (frob J) ^ 8 = (frob J) ^ 4 * (frob J) ^ 4 := by ring
    rw [heq8] at hbound8
    exact le_of_mul_le_mul_right hbound8 (pow_pos hf_pos 4)
  exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (by positivity) hbound4

/-! ### Section 7: Gap–Trace Identity, Young Inequalities, and `theorem_11_1_lower` -/

private lemma gap_eq_two_log_volFrac_sub_log_det {n : ℕ} {K : Set (Space n)}
    (hK : SymmBody K) (hMdet : 0 < ((3 : ℝ) • cov (unif K)).det) :
    gap (unif K) = 2 * Real.log (volFrac K) - Real.log ((3 : ℝ) • cov (unif K)).det := by
  set M : Mat n := (3 : ℝ) • cov (unif K)
  have hvol_pos : 0 < vol K := hK.vol_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hp_pos : 0 < volFrac K := div_pos hvol_pos h2pos
  have hent : entropy (unif K) = Real.log (volFrac K) + (n : ℝ) * Real.log 2 := by
    rw [hK.toConvexBody.entropy_unif]
    have hvol : vol K = volFrac K * (2 : ℝ) ^ n := by
      unfold volFrac; exact (div_mul_cancel₀ _ h2pos.ne').symm
    rw [hvol, Real.log_mul hp_pos.ne' h2pos.ne', Real.log_pow]
  have hcov : generalCov (unif K) = (1 / 3 : ℝ) • M := by
    rw [generalCov_eq_cov_of_even hK.evenLogConcave.even]
    dsimp only [M]; rw [smul_smul]; norm_num
  have hdet : Real.log (generalCov (unif K)).det = -(n : ℝ) * Real.log 3 + Real.log M.det := by
    rw [hcov, Matrix.det_smul, Fintype.card_fin,
      Real.log_mul (pow_ne_zero n (by norm_num)) hMdet.ne', Real.log_pow,
      one_div, Real.log_inv]
    ring
  have hlog12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = (2 : ℝ) ^ 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [gap, hent, hdet, hlog12]
  ring

private lemma missingTrace_eq_volFrac_mul_sub_trace {n : ℕ} {K : Set (Space n)}
    (hK : ConvexBody K) (hsub : K ⊆ cube n) :
    missingTrace K = volFrac K * ((n : ℝ) - ((3 : ℝ) • cov (unif K)).trace) := by
  rw [missingTrace_eq_volFrac_mul hK hsub]
  congr 2
  have htr : ((3 : ℝ) • cov (unif K)).trace =
      3 * ∑ i : Fin n, ∫ x : Space n, (x i) ^ 2 * unif K x := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, cov, Matrix.of_apply, sq]
  rw [htr, meanSqRadius, ← integral_finset_sum_local Finset.univ
    (fun i _ => integrable_mul_unif hK (by fun_prop))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; unfold sqNorm; rw [Finset.sum_mul]

private lemma young_half {a d ε : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hε : 0 < ε) :
    a * Real.sqrt (a * d) ≤ ε * d + a ^ 3 / (4 * ε) := by
  have hsq : (a * Real.sqrt (a * d)) ^ 2 ≤ (ε * d + a ^ 3 / (4 * ε)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha hd)]
    have hdiff : (ε * d + a ^ 3 / (4 * ε)) ^ 2 - a ^ 2 * (a * d) =
        (ε * d - a ^ 3 / (4 * ε)) ^ 2 := by
      field_simp [hε.ne']; ring
    linarith [sq_nonneg (ε * d - a ^ 3 / (4 * ε))]
  have hlhs : 0 ≤ a * Real.sqrt (a * d) := mul_nonneg ha (Real.sqrt_nonneg _)
  have hrhs : 0 ≤ ε * d + a ^ 3 / (4 * ε) := by positivity
  nlinarith

private lemma young_three_fourths {a d ε : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hε : 0 < ε) :
    a * d ^ ((3 : ℝ) / 4) ≤ ε * d + a ^ 4 / ε ^ 3 := by
  have hlhs : 0 ≤ a * d ^ ((3 : ℝ) / 4) := mul_nonneg ha (Real.rpow_nonneg hd _)
  have hrhs : 0 ≤ ε * d + a ^ 4 / ε ^ 3 := by positivity
  have hpow4 : (a * d ^ ((3 : ℝ) / 4)) ^ 4 ≤ (ε * d + a ^ 4 / ε ^ 3) ^ 4 := by
    have hlhs4 : (a * d ^ ((3 : ℝ) / 4)) ^ 4 = a ^ 4 * d ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast (d ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hd]
      norm_num
    set A : ℝ := ε * d
    set B : ℝ := a ^ 4 / ε ^ 3
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hexp : (A + B) ^ 4 = A ^ 4 + 4 * A ^ 3 * B + 6 * A ^ 2 * B ^ 2 + 4 * A * B ^ 3 + B ^ 4 := by
      ring
    have hterm : 4 * A ^ 3 * B = 4 * a ^ 4 * d ^ 3 := by
      dsimp only [A, B]; field_simp [hε.ne']
    rw [hlhs4]
    have h1 : 0 ≤ A ^ 4 := by positivity
    have h2 : 0 ≤ 6 * A ^ 2 * B ^ 2 := by positivity
    have h3 : 0 ≤ 4 * A * B ^ 3 := by positivity
    have h4 : 0 ≤ B ^ 4 := by positivity
    have h5 : 0 ≤ a ^ 4 * d ^ 3 := by positivity
    linarith
  exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) hrhs hpow4

private lemma rpow_three_fourths_sq_le {a d : ℝ} (hd : 0 ≤ d) (hda : d ≤ a) :
    (d ^ ((3 : ℝ) / 4)) ^ 2 ≤ Real.sqrt a * d := by
  have ha : 0 ≤ a := le_trans hd hda
  have hlhs : 0 ≤ (d ^ ((3 : ℝ) / 4)) ^ 2 := sq_nonneg _
  have hrhs : 0 ≤ Real.sqrt a * d := mul_nonneg (Real.sqrt_nonneg a) hd
  have hsq : ((d ^ ((3 : ℝ) / 4)) ^ 2) ^ 2 ≤ (Real.sqrt a * d) ^ 2 := by
    have h1 : ((d ^ ((3 : ℝ) / 4)) ^ 2) ^ 2 = d ^ 3 := by
      rw [show ((d ^ ((3 : ℝ) / 4)) ^ 2) ^ 2 = (d ^ ((3 : ℝ) / 4)) ^ 4 by ring,
        ← Real.rpow_natCast (d ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hd]
      norm_num
    rw [h1, mul_pow, Real.sq_sqrt ha]
    nlinarith [sq_nonneg d]
  nlinarith

private lemma rpow_three_fourths_cube_le {a d : ℝ} (hd : 0 ≤ d) (hda : d ≤ a) (ha1 : a ≤ 1) :
    (d ^ ((3 : ℝ) / 4)) ^ 3 ≤ a * d := by
  have ha : 0 ≤ a := le_trans hd hda
  have hpow4 : ((d ^ ((3 : ℝ) / 4)) ^ 3) ^ 4 ≤ (a * d) ^ 4 := by
    have h1 : ((d ^ ((3 : ℝ) / 4)) ^ 3) ^ 4 = d ^ 9 := by
      have h12 : ((d ^ ((3 : ℝ) / 4)) ^ 3) ^ 4 = (d ^ ((3 : ℝ) / 4)) ^ 12 := by ring
      rw [h12, ← Real.rpow_natCast (d ^ ((3 : ℝ) / 4)) 12, ← Real.rpow_mul hd]
      norm_num
    rw [h1, mul_pow]
    have hd1 : d ≤ 1 := le_trans hda ha1
    have hd5 : d ^ 5 ≤ a ^ 4 := by
      have h4 : d ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ hd hda 4
      have h54 : d ^ 5 ≤ d ^ 4 := by
        calc d ^ 5 = d ^ 4 * d := by ring
          _ ≤ d ^ 4 * 1 := mul_le_mul_of_nonneg_left hd1 (pow_nonneg hd 4)
          _ = d ^ 4 := mul_one _
      linarith
    calc d ^ 9 = d ^ 5 * d ^ 4 := by ring
      _ ≤ a ^ 4 * d ^ 4 := mul_le_mul_of_nonneg_right hd5 (pow_nonneg hd 4)
  exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (mul_nonneg ha hd) hpow4

private lemma frob_sub_one_bounds {n : ℕ} {M B B₀ : Mat n}
    {a d c₀ C_row C_u C_diff C_E C_B C_M ε u_sum : ℝ}
    (ha_nn : 0 ≤ a) (ha_tenth : a ≤ 1 / 10) (hd_nn : 0 ≤ d) (hd_le_a : d ≤ a)
    (hc₀ : 0 < c₀) (_hC_row : 0 < C_row) (hC_u : 0 < C_u) (hC_diff : 0 < C_diff)
    (hC_E : 0 < C_E) (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hε : 0 < ε)
    (hu_nn : 0 ≤ u_sum)
    (hC_E_def : C_E = 100 + 2 * Real.sqrt C_diff + C_row ^ 2)
    (hC_B_def : C_B = 3 * (1 + 2 * C_u))
    (hC_M_def : C_M = C_B + 3 * C_E)
    (hε_def : ε = c₀ / (32 * C_B * C_E))
    (ha_4M : a ≤ 1 / (4 * C_M))
    (ha_4M2 : a ≤ (1 / (4 * C_M)) ^ 2)
    (ha_lin : a ≤ c₀ / (16 * (12 * C_u + 18 * C_u ^ 2 + 6 * C_E ^ 2 + 4 * C_M ^ 3)))
    (ha_sqrt : a ≤ (c₀ / (48 * C_E ^ 2)) ^ 2)
    (hfB_le : frob B ≤ C_row * a)
    (hdiff_frobSq : frobSq (B - B₀) ≤ C_diff * (a * d + a ^ 4))
    (hB₀_sym_sq : frobSq (B₀ + B₀ᵀ) ≤ 6 * u_sum ^ 2)
    (hu_tr : |u_sum - a| ≤ C_u * (d + a ^ 2))
    (hcov_diff : frob (M - (1 + B) * (1 + B)ᵀ) ≤ 100 * d ^ ((3 : ℝ) / 4)) :
    frob (M - 1) ≤ 1 / 2 ∧
      frobSq (M - 1) ≤ 6 * a ^ 2 + (c₀ / 2) * d +
        (12 * C_u + 6 * C_u ^ 2 + 4 * C_B * C_E * (1 / (4 * ε) + 1 / ε ^ 3 + 1) + 6 * C_E ^ 2) * a ^ 3 ∧
      (frob (M - 1)) ^ 3 ≤ (c₀ / 8) * d + 4 * C_M ^ 3 * a ^ 3 := by
  set M_P : Mat n := (1 + B) * (1 + B)ᵀ
  set E₀ : Mat n := (M - M_P) + (B - B₀) + (B - B₀)ᵀ + B * Bᵀ
  have hM_sub_eq : M - 1 = (B₀ + B₀ᵀ) + E₀ := by
    dsimp only [E₀, M_P]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.transpose_sub]
    simp only [Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  have hf_diff : frob (B - B₀) ≤ Real.sqrt C_diff * (Real.sqrt (a * d) + a ^ 2) := by
    have hsq : frobSq (B - B₀) ≤ (Real.sqrt C_diff * (Real.sqrt (a * d) + a ^ 2)) ^ 2 := by
      have had : 0 ≤ a * d := mul_nonneg ha_nn hd_nn
      have h1 : a * d + a ^ 4 ≤ (Real.sqrt (a * d) + a ^ 2) ^ 2 := by
        have := Real.sq_sqrt had
        nlinarith [Real.sqrt_nonneg (a * d), sq_nonneg a]
      rw [mul_pow, Real.sq_sqrt hC_diff.le]
      exact hdiff_frobSq.trans (mul_le_mul_of_nonneg_left h1 hC_diff.le)
    rw [← frob_sq] at hsq
    nlinarith [frob_nonneg (B - B₀), mul_nonneg (Real.sqrt_nonneg C_diff)
      (add_nonneg (Real.sqrt_nonneg (a * d)) (sq_nonneg a))]
  have hfE₀ : frob E₀ ≤ C_E * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2) := by
    have h1 := frob_add_le ((M - M_P) + (B - B₀) + (B - B₀)ᵀ) (B * Bᵀ)
    have h2 := frob_add_le ((M - M_P) + (B - B₀)) (B - B₀)ᵀ
    have h3 := frob_add_le (M - M_P) (B - B₀)
    have h4 := frob_mul_le B Bᵀ
    rw [frob_transpose] at h2 h4
    have hB2 : frob B * frob B ≤ C_row ^ 2 * a ^ 2 := by nlinarith [frob_nonneg B]
    have hd34_nn : 0 ≤ d ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hd_nn _
    have hsad_nn : 0 ≤ Real.sqrt (a * d) := Real.sqrt_nonneg _
    have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
    have h100 : 100 * d ^ ((3 : ℝ) / 4) ≤ 100 * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2) := by
      linarith
    have hdiff2 : 2 * Real.sqrt C_diff * (Real.sqrt (a * d) + a ^ 2) ≤
        2 * Real.sqrt C_diff * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hrow2 : C_row ^ 2 * a ^ 2 ≤ C_row ^ 2 * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg C_row)
    rw [hC_E_def]; linarith
  have hu_le : u_sum ≤ a + C_u * (d + a ^ 2) := by linarith [(abs_le.mp hu_tr).2]
  have hu_le_lin : u_sum ≤ (1 + 2 * C_u) * a := by
    have ha2_le : a ^ 2 ≤ a := by nlinarith only [ha_nn, ha_tenth]
    nlinarith only [hu_le, hd_le_a, ha2_le, hC_u]
  have hfB₀ : frob (B₀ + B₀ᵀ) ≤ C_B * a := by
    have hsq : frobSq (B₀ + B₀ᵀ) ≤ (C_B * a) ^ 2 := by
      have h9 : 6 * u_sum ^ 2 ≤ 9 * ((1 + 2 * C_u) * a) ^ 2 := by
        nlinarith only [hu_nn, hu_le_lin, ha_nn, hC_u]
      calc frobSq (B₀ + B₀ᵀ) ≤ 6 * u_sum ^ 2 := hB₀_sym_sq
        _ ≤ 9 * ((1 + 2 * C_u) * a) ^ 2 := h9
        _ = (C_B * a) ^ 2 := by rw [hC_B_def]; ring
    rw [← frob_sq] at hsq
    nlinarith only [hsq, frob_nonneg (B₀ + B₀ᵀ), mul_nonneg hC_B.le ha_nn]
  have hfM_lin : frob (M - 1) ≤ C_M * (a + d ^ ((3 : ℝ) / 4)) := by
    rw [hM_sub_eq]
    have htri := frob_add_le (B₀ + B₀ᵀ) E₀
    have hsad_le : Real.sqrt (a * d) ≤ a := by
      have : a * d ≤ a ^ 2 := by nlinarith only [ha_nn, hd_le_a]
      calc Real.sqrt (a * d) ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt this
        _ = a := Real.sqrt_sq ha_nn
    have ha2_le : a ^ 2 ≤ a := by nlinarith only [ha_nn, ha_tenth]
    have hd34_nn : 0 ≤ d ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hd_nn _
    have hE_le : frob E₀ ≤ 3 * C_E * (a + d ^ ((3 : ℝ) / 4)) := by
      have h1 : d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2 ≤ 3 * (a + d ^ ((3 : ℝ) / 4)) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hC_E.le
      linarith
    have hB_le : C_B * a ≤ C_B * (a + d ^ ((3 : ℝ) / 4)) := by
      nlinarith only [hC_B, hd34_nn]
    rw [hC_M_def]; linarith
  have hfM_half : frob (M - 1) ≤ 1 / 2 := by
    have hd34_le : d ^ ((3 : ℝ) / 4) ≤ 1 / (4 * C_M) := by
      have h1 : d ^ ((3 : ℝ) / 4) ≤ Real.sqrt a := by
        have hsq : (d ^ ((3 : ℝ) / 4)) ^ 2 ≤ (Real.sqrt a) ^ 2 := by
          rw [Real.sq_sqrt ha_nn]
          calc (d ^ ((3 : ℝ) / 4)) ^ 2 ≤ Real.sqrt a * d := rpow_three_fourths_sq_le hd_nn hd_le_a
            _ ≤ 1 * a := by
              have hsa1 : Real.sqrt a ≤ 1 := by
                calc Real.sqrt a ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
                  _ = 1 := Real.sqrt_one
              nlinarith only [hsa1, hd_nn, hd_le_a]
            _ = a := one_mul a
        nlinarith only [hsq, Real.rpow_nonneg hd_nn ((3 : ℝ) / 4), Real.sqrt_nonneg a]
      have h2 : Real.sqrt a ≤ 1 / (4 * C_M) := by
        calc Real.sqrt a ≤ Real.sqrt ((1 / (4 * C_M)) ^ 2) := Real.sqrt_le_sqrt ha_4M2
          _ = 1 / (4 * C_M) := Real.sqrt_sq (by positivity)
      linarith
    have hsum : a + d ^ ((3 : ℝ) / 4) ≤ 1 / (2 * C_M) := by
      have hhalf : 1 / (4 * C_M) + 1 / (4 * C_M) = 1 / (2 * C_M) := by
        field_simp [hC_M.ne']; ring
      linarith
    calc frob (M - 1) ≤ C_M * (a + d ^ ((3 : ℝ) / 4)) := hfM_lin
      _ ≤ C_M * (1 / (2 * C_M)) := mul_le_mul_of_nonneg_left hsum hC_M.le
      _ = 1 / 2 := by field_simp [hC_M.ne']
  have hM_sq_bound : frobSq (M - 1) ≤ 6 * a ^ 2 + (c₀ / 2) * d +
      (12 * C_u + 6 * C_u ^ 2 + 4 * C_B * C_E * (1 / (4 * ε) + 1 / ε ^ 3 + 1) + 6 * C_E ^ 2) * a ^ 3 := by
    have htri : frob (M - 1) ≤ frob (B₀ + B₀ᵀ) + frob E₀ := by
      rw [hM_sub_eq]; exact frob_add_le _ _
    have hsq_exp : frobSq (M - 1) ≤
        frobSq (B₀ + B₀ᵀ) + 2 * frob (B₀ + B₀ᵀ) * frob E₀ + frobSq E₀ := by
      rw [← frob_sq (M - 1), ← frob_sq (B₀ + B₀ᵀ), ← frob_sq E₀]
      nlinarith only [htri, frob_nonneg (M - 1), frob_nonneg (B₀ + B₀ᵀ), frob_nonneg E₀]
    have ha_piece : frobSq (B₀ + B₀ᵀ) ≤
        6 * a ^ 2 + (12 * C_u + 18 * C_u ^ 2) * a * d + (12 * C_u + 6 * C_u ^ 2) * a ^ 3 := by
      have hu2 : u_sum ^ 2 ≤ (a + C_u * (d + a ^ 2)) ^ 2 := by
        nlinarith only [hu_nn, hu_le, ha_nn, hd_nn, hC_u]
      have hd2 : d ^ 2 ≤ a * d := by nlinarith only [hd_nn, hd_le_a]
      have ha2d : a ^ 2 * d ≤ a * d := by
        have : a ^ 2 ≤ a := by nlinarith only [ha_nn, ha_tenth]
        nlinarith only [this, hd_nn]
      have ha4 : a ^ 4 ≤ a ^ 3 := by
        have h3 : 0 ≤ a ^ 3 := pow_nonneg ha_nn 3
        nlinarith only [h3, ha_tenth]
      have h6 := hB₀_sym_sq.trans (mul_le_mul_of_nonneg_left hu2 (by norm_num))
      nlinarith only [h6, hd2, ha2d, ha4, hC_u, sq_nonneg C_u]
    have hb_piece : 2 * frob (B₀ + B₀ᵀ) * frob E₀ ≤
        (c₀ / 8) * d + 4 * C_B * C_E * (1 / (4 * ε) + 1 / ε ^ 3 + 1) * a ^ 3 := by
      have hy1 := young_half ha_nn hd_nn hε
      have hy2 := young_three_fourths ha_nn hd_nn hε
      have ha4 : a ^ 4 ≤ a ^ 3 := by nlinarith only [pow_nonneg ha_nn 3, ha_tenth]
      have hy2' : a * d ^ ((3 : ℝ) / 4) ≤ ε * d + (1 / ε ^ 3) * a ^ 3 := by
        have : a ^ 4 / ε ^ 3 ≤ (1 / ε ^ 3) * a ^ 3 := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right ha4 (pow_nonneg hε.le 3)
        linarith
      have hprod : 2 * frob (B₀ + B₀ᵀ) * frob E₀ ≤
          2 * (C_B * a) * (C_E * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2)) := by
        have h1 : 2 * frob (B₀ + B₀ᵀ) ≤ 2 * (C_B * a) := by linarith
        exact mul_le_mul h1 hfE₀ (frob_nonneg E₀) (by positivity)
      have hsum_y : a * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2) ≤
          2 * ε * d + (1 / (4 * ε) + 1 / ε ^ 3 + 1) * a ^ 3 := by
        have h1 : a ^ 3 / (4 * ε) = (1 / (4 * ε)) * a ^ 3 := by ring
        linarith
      have h2ε : 2 * C_B * C_E * (2 * ε) = c₀ / 8 := by
        rw [hε_def]; field_simp [hC_B.ne', hC_E.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left hsum_y (show (0 : ℝ) ≤ 2 * C_B * C_E by positivity)
      have hrew : 2 * (C_B * a) * (C_E * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2)) =
          (2 * C_B * C_E) * (a * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2)) := by ring
      have hexp : 2 * C_B * C_E * (2 * ε * d + (1 / (4 * ε) + 1 / ε ^ 3 + 1) * a ^ 3) =
          (2 * C_B * C_E * (2 * ε)) * d + 2 * C_B * C_E * (1 / (4 * ε) + 1 / ε ^ 3 + 1) * a ^ 3 := by ring
      rw [hexp, h2ε] at hmul
      have hC_pos : 0 ≤ 2 * C_B * C_E * (1 / (4 * ε) + 1 / ε ^ 3 + 1) * a ^ 3 := by positivity
      linarith only [hprod, hrew, hmul, hC_pos]
    have hc_piece : frobSq E₀ ≤ 3 * C_E ^ 2 * Real.sqrt a * d + 3 * C_E ^ 2 * a * d + 3 * C_E ^ 2 * a ^ 3 := by
      have hsq : frobSq E₀ ≤ (C_E * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2)) ^ 2 := by
        rw [← frob_sq]
        have hrhs_nn : 0 ≤ C_E * (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2) := by positivity
        nlinarith only [hfE₀, frob_nonneg E₀, hrhs_nn]
      have h3sq : (d ^ ((3 : ℝ) / 4) + Real.sqrt (a * d) + a ^ 2) ^ 2 ≤
          3 * (d ^ ((3 : ℝ) / 4)) ^ 2 + 3 * (Real.sqrt (a * d)) ^ 2 + 3 * (a ^ 2) ^ 2 := by
        nlinarith only [sq_nonneg (d ^ ((3 : ℝ) / 4) - Real.sqrt (a * d)),
          sq_nonneg (d ^ ((3 : ℝ) / 4) - a ^ 2), sq_nonneg (Real.sqrt (a * d) - a ^ 2)]
      have h1 := rpow_three_fourths_sq_le hd_nn hd_le_a
      have h2 : (Real.sqrt (a * d)) ^ 2 = a * d := Real.sq_sqrt (mul_nonneg ha_nn hd_nn)
      have h3 : (a ^ 2) ^ 2 ≤ a ^ 3 := by
        have : a ^ 4 ≤ a ^ 3 := by nlinarith only [pow_nonneg ha_nn 3, ha_tenth]
        linarith [show (a ^ 2) ^ 2 = a ^ 4 by ring]
      have hE_mul := mul_le_mul_of_nonneg_left h3sq (sq_nonneg C_E)
      rw [mul_pow] at hsq
      nlinarith only [hsq, hE_mul, h1, h2, h3, sq_nonneg C_E]
    have hcoeff_a : (12 * C_u + 18 * C_u ^ 2 + 3 * C_E ^ 2) * a ≤ c₀ / 16 := by
      have hden : 0 < 12 * C_u + 18 * C_u ^ 2 + 6 * C_E ^ 2 + 4 * C_M ^ 3 := by positivity
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (12 * C_u + 18 * C_u ^ 2 + 6 * C_E ^ 2 + 4 * C_M ^ 3))).mp ha_lin
      nlinarith only [h2, ha_nn, sq_nonneg C_E, pow_nonneg hC_M.le 3]
    have hcoeff_sqrt : 3 * C_E ^ 2 * Real.sqrt a ≤ c₀ / 16 := by
      have h2 : Real.sqrt a ≤ c₀ / (48 * C_E ^ 2) := by
        calc Real.sqrt a ≤ Real.sqrt ((c₀ / (48 * C_E ^ 2)) ^ 2) := Real.sqrt_le_sqrt ha_sqrt
          _ = c₀ / (48 * C_E ^ 2) := Real.sqrt_sq (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 3 * C_E ^ 2 by positivity)
      have h4 : 3 * C_E ^ 2 * (c₀ / (48 * C_E ^ 2)) = c₀ / 16 := by
        field_simp [hC_E.ne']; ring
      linarith
    have h1_d := mul_le_mul_of_nonneg_right hcoeff_a hd_nn
    have h1_d' : (12 * C_u + 18 * C_u ^ 2) * a * d + 3 * C_E ^ 2 * a * d ≤ c₀ / 16 * d := by
      have heq : (12 * C_u + 18 * C_u ^ 2 + 3 * C_E ^ 2) * a * d =
          (12 * C_u + 18 * C_u ^ 2) * a * d + 3 * C_E ^ 2 * a * d := by ring
      linarith only [h1_d, heq]
    have h2_d := mul_le_mul_of_nonneg_right hcoeff_sqrt hd_nn
    have hE3 : 0 ≤ 3 * C_E ^ 2 * a ^ 3 := by positivity
    have hcd_nn : 0 ≤ c₀ * d := mul_nonneg hc₀.le hd_nn
    linarith only [hsq_exp, ha_piece, hb_piece, hc_piece, h1_d', h2_d, hE3, hcd_nn]
  have hM_cub_bound : (frob (M - 1)) ^ 3 ≤ (c₀ / 8) * d + 4 * C_M ^ 3 * a ^ 3 := by
    have hcub : (frob (M - 1)) ^ 3 ≤ 4 * C_M ^ 3 * a ^ 3 + 4 * C_M ^ 3 * (d ^ ((3 : ℝ) / 4)) ^ 3 := by
      have h1 : (frob (M - 1)) ^ 3 ≤ (C_M * (a + d ^ ((3 : ℝ) / 4))) ^ 3 :=
        pow_le_pow_left₀ (frob_nonneg _) hfM_lin 3
      have h2 : (a + d ^ ((3 : ℝ) / 4)) ^ 3 ≤ 4 * (a ^ 3 + (d ^ ((3 : ℝ) / 4)) ^ 3) := by
        have hd34_nn : 0 ≤ d ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hd_nn _
        nlinarith only [ha_nn, hd34_nn, sq_nonneg (a - d ^ ((3 : ℝ) / 4))]
      rw [mul_pow] at h1
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hC_M.le 3)
      have heq : C_M ^ 3 * (4 * (a ^ 3 + (d ^ ((3 : ℝ) / 4)) ^ 3)) =
          4 * C_M ^ 3 * a ^ 3 + 4 * C_M ^ 3 * (d ^ ((3 : ℝ) / 4)) ^ 3 := by ring
      linarith only [h1, h3, heq]
    have hd3 := rpow_three_fourths_cube_le hd_nn hd_le_a (by linarith)
    have hcoeff_M : 4 * C_M ^ 3 * a ≤ c₀ / 16 := by
      have hden : 0 < 12 * C_u + 18 * C_u ^ 2 + 6 * C_E ^ 2 + 4 * C_M ^ 3 := by positivity
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (12 * C_u + 18 * C_u ^ 2 + 6 * C_E ^ 2 + 4 * C_M ^ 3))).mp ha_lin
      nlinarith only [h2, ha_nn, hC_u, sq_nonneg C_u, sq_nonneg C_E]
    have hM_d := mul_le_mul_of_nonneg_right hcoeff_M hd_nn
    have h4_mul := mul_le_mul_of_nonneg_left hd3 (show (0 : ℝ) ≤ 4 * C_M ^ 3 by positivity)
    have hcd_nn : 0 ≤ c₀ * d := mul_nonneg hc₀.le hd_nn
    have hassoc : 4 * C_M ^ 3 * (a * d) = 4 * C_M ^ 3 * a * d := by ring
    linarith only [hcub, h4_mul, hassoc, hM_d, hcd_nn]
  exact ⟨hfM_half, hM_sq_bound, hM_cub_bound⟩

private lemma trace_lower_of_frob_bounds {n : ℕ} {K : Set (Space n)} (hK : SymmBody K)
    (hsub : K ⊆ cube n) {c₀ C_3 C_4 : ℝ} (hc₀ : 0 < c₀)
    (ha_nn : 0 ≤ missingFrac K) (ha_lt1 : missingFrac K < 1)
    (hp_pos : 0 < volFrac K) (hp_half : 1 / 2 ≤ volFrac K) (hp_le1 : volFrac K ≤ 1)
    (hd_nn : 0 ≤ distCube (unif K))
    (hgap_ge : c₀ * distCube (unif K) ≤ gap (unif K))
    (hfM_half : frob ((3 : ℝ) • cov (unif K) - 1) ≤ 1 / 2)
    (hM_sq_bound : frobSq ((3 : ℝ) • cov (unif K) - 1) ≤
      6 * (missingFrac K) ^ 2 + (c₀ / 2) * distCube (unif K) + (2 * C_3) * (missingFrac K) ^ 3)
    (hM_cub_bound : (frob ((3 : ℝ) • cov (unif K) - 1)) ^ 3 ≤
      (c₀ / 8) * distCube (unif K) + C_4 * (missingFrac K) ^ 3) :
    2 * missingFrac K - 4 * (missingFrac K) ^ 2 + (c₀ / 8) * distCube (unif K) -
      (1 + C_3 + C_4) * (missingFrac K) ^ 3 ≤ missingTrace K := by
  set a : ℝ := missingFrac K
  set p : ℝ := volFrac K
  set d : ℝ := distCube (unif K)
  set M : Mat n := (3 : ℝ) • cov (unif K)
  have hM_symm : Mᵀ = M := by
    ext i j; simp only [M, Matrix.transpose_apply, Matrix.smul_apply, cov, Matrix.of_apply]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hM_pd : M.PosDef := posDef_of_symm_frob_sub_one_le hM_symm hfM_half
  have hlogM := log_det_ge_trace_sub_half_frobSq hM_pd hfM_half
  have hgap_eq : gap (unif K) = 2 * Real.log p - Real.log M.det :=
    gap_eq_two_log_volFrac_sub_log_det hK hM_pd.det_pos
  have hT_eq : missingTrace K = p * ((n : ℝ) - M.trace) :=
    missingTrace_eq_volFrac_mul_sub_trace hK.toConvexBody hsub
  have hT_ge : p * gap (unif K) - 2 * p * Real.log p - (1 / 2 : ℝ) * p * frobSq (M - 1) -
      p * (frob (M - 1)) ^ 3 ≤ missingTrace K := by
    rw [hT_eq]
    have hinner : gap (unif K) - 2 * Real.log p - (1 / 2 : ℝ) * frobSq (M - 1) -
        (frob (M - 1)) ^ 3 ≤ (n : ℝ) - M.trace := by
      linarith only [hlogM, hgap_eq]
    have hmul := mul_le_mul_of_nonneg_left hinner hp_pos.le
    linarith only [hmul]
  have hterm1 : (c₀ / 2) * d ≤ p * gap (unif K) := by
    have h1 : p * (c₀ * d) ≤ p * gap (unif K) := mul_le_mul_of_nonneg_left hgap_ge hp_pos.le
    have h2 : (1 / 2 : ℝ) * (c₀ * d) ≤ p * (c₀ * d) :=
      mul_le_mul_of_nonneg_right hp_half (mul_nonneg hc₀.le hd_nn)
    linarith only [h1, h2]
  have hterm2 : 2 * a - a ^ 2 - a ^ 3 ≤ -2 * p * Real.log p := by
    have hp_eq : p = 1 - a := by have : a = 1 - p := rfl; linarith only [this]
    have hlogp : Real.log p ≤ -a - a ^ 2 / 2 := by
      rw [hp_eq]; exact log_one_sub_le_quad ha_nn ha_lt1
    have hmul : -2 * p * (-a - a ^ 2 / 2) ≤ -2 * p * Real.log p := by
      nlinarith only [hp_pos, hlogp]
    have h2a : 2 * a - a ^ 2 - a ^ 3 = -2 * p * (-a - a ^ 2 / 2) := by
      rw [hp_eq]; ring
    linarith only [hmul, h2a]
  have hterm3 : (1 / 2 : ℝ) * p * frobSq (M - 1) ≤
      3 * a ^ 2 + (c₀ / 4) * d + C_3 * a ^ 3 := by
    have hp_mul : p * frobSq (M - 1) ≤ frobSq (M - 1) :=
      mul_le_of_le_one_left (frobSq_nonneg _) hp_le1
    linarith only [hp_mul, hM_sq_bound]
  have hterm4 : p * (frob (M - 1)) ^ 3 ≤ (c₀ / 8) * d + C_4 * a ^ 3 := by
    have hp_mul : p * (frob (M - 1)) ^ 3 ≤ (frob (M - 1)) ^ 3 :=
      mul_le_of_le_one_left (pow_nonneg (frob_nonneg _) 3) hp_le1
    linarith only [hp_mul, hM_cub_bound]
  linarith only [hT_ge, hterm1, hterm2, hterm3, hterm4]

/-- **Theorem 11.1 Part 1 (`th:second`, §11).**
Given `Inputs.Goel278G` (via `theorem_1_2_proof`) and `lem_rowfit`, there exist absolute
constants `c, C > 0` such that for every `n ≥ 1` and every `SymmBody K ⊆ cube n`,
`2 * missingFrac K - 4 * (missingFrac K)^2 + c * distCube (unif K) - C * (missingFrac K)^3 ≤ missingTrace K`. -/
theorem theorem_11_1_lower (hG : Inputs.Goel278G) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (K : Set (Space n)), SymmBody K → K ⊆ cube n →
        2 * missingFrac K - 4 * (missingFrac K) ^ 2 +
          c * distCube (unif K) - C * (missingFrac K) ^ 3 ≤ missingTrace K := by
  obtain ⟨c₀, δ₀, hc₀, hδ₀, hbody⟩ := RowFitBody.theorem_1_2_proof hG
  obtain ⟨c_rf, _, hc_rf, _, hrf⟩ := RowNormTV.lem_rowfit
  let C_row : ℝ := 3 / c_rf + 1
  have hC_row_pos : 0 < C_row := by positivity
  let C_t : ℝ := max 8 (1 + 5 * C_row ^ 2)
  have hC_t_pos : 0 < C_t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_u : ℝ := C_t + 8 + 64 * C_row ^ 2
  have hC_u_pos : 0 < C_u := by positivity
  let C_diff : ℝ := (8 + 64 * C_row ^ 2) ^ 2 * 2 + 80 * C_row + 4 * C_row ^ 5
  have hC_diff_pos : 0 < C_diff := by positivity
  let C_E : ℝ := 100 + 2 * Real.sqrt C_diff + C_row ^ 2
  have hC_E_pos : 0 < C_E := by positivity
  let C_B : ℝ := 3 * (1 + 2 * C_u)
  have hC_B_pos : 0 < C_B := by positivity
  let C_M : ℝ := C_B + 3 * C_E
  have hC_M_pos : 0 < C_M := by positivity
  let ε : ℝ := c₀ / (32 * C_B * C_E)
  have hε_pos : 0 < ε := by positivity
  let a₁ : ℝ := min δ₀ (min (c_rf / 7) (min (1 / (6 * C_row)) (1 / 10)))
  let a₂ : ℝ := min (1 / (4 * C_M)) ((1 / (4 * C_M)) ^ 2)
  let a₃ : ℝ := min (c₀ / (16 * (12 * C_u + 18 * C_u ^ 2 + 6 * C_E ^ 2 + 4 * C_M ^ 3)))
    ((c₀ / (48 * C_E ^ 2)) ^ 2)
  let a₀ : ℝ := min a₁ (min a₂ a₃)
  have ha₁_pos : 0 < a₁ := lt_min hδ₀ (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have ha₂_pos : 0 < a₂ := lt_min (by positivity) (by positivity)
  have ha₃_pos : 0 < a₃ := lt_min (by positivity) (by positivity)
  have ha₀_pos : 0 < a₀ := lt_min ha₁_pos (lt_min ha₂_pos ha₃_pos)
  let c_out : ℝ := c₀ / 8
  have hc_out_pos : 0 < c_out := by positivity
  let C_3 : ℝ := 6 * C_u + 3 * C_u ^ 2 + 2 * C_B * C_E * (1 / (4 * ε) + 1 / ε ^ 3 + 1) + 3 * C_E ^ 2
  let C_4 : ℝ := 4 * C_M ^ 3
  let C_small : ℝ := 1 + C_3 + C_4
  let C_out : ℝ := max C_small ((2 + c_out) / a₀ ^ 2)
  have hC_out_pos : 0 < C_out := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c_out, C_out, hc_out_pos, hC_out_pos, fun n hn K hK hsub => ?_⟩
  set a : ℝ := missingFrac K
  set p : ℝ := volFrac K
  set d : ℝ := distCube (unif K)
  have hbb := basic_body_bounds hn hK hsub
  have hp_pos : 0 < p := hbb.1
  have hp_le1 : p ≤ 1 := hbb.2.1
  have ha_nn : 0 ≤ a := hbb.2.2.1
  have ha_lt1 : a < 1 := hbb.2.2.2.1
  have hd_nn : 0 ≤ d := hbb.2.2.2.2.1
  have hd_le_a : d ≤ a := hbb.2.2.2.2.2.1
  have hT_nn : 0 ≤ missingTrace K := hbb.2.2.2.2.2.2
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have hd0 : d = 0 := le_antisymm (by linarith) hd_nn
    rw [← ha0, hd0]
    nlinarith
  rcases lt_or_ge a₀ a with ha_big | ha_le
  · have hC_ge : (2 + c_out) / a₀ ^ 2 ≤ C_out := le_max_right _ _
    have hmul : (2 + c_out) * a ≤ C_out * a ^ 3 := by
      have ha2 : a₀ ^ 2 ≤ a ^ 2 := by nlinarith only [ha₀_pos, ha_big]
      have h1 : 2 + c_out ≤ C_out * a₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos ha₀_pos)).mp hC_ge
      have h2 : 2 + c_out ≤ C_out * a ^ 2 := by nlinarith only [h1, ha2, hC_out_pos]
      nlinarith only [h2, ha_pos]
    have h4a2 : 0 ≤ 4 * a ^ 2 := by positivity
    nlinarith only [hmul, h4a2, hd_le_a, hc_out_pos, hT_nn]
  have ha_a1 : a ≤ a₁ := ha_le.trans (min_le_left _ _)
  have ha_a2 : a ≤ a₂ := ha_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha_a3 : a ≤ a₃ := ha_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha_δ₀ : a ≤ δ₀ := ha_a1.trans (min_le_left _ _)
  have ha_rf : 3 * a < c_rf / 2 := by
    have : a ≤ c_rf / 7 := ha_a1.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this, hc_rf]
  have ha_frob : C_row * a ≤ 1 / 6 := by
    have : a ≤ 1 / (6 * C_row) := ha_a1.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 := mul_le_mul_of_nonneg_left this hC_row_pos.le
    have h2 : C_row * (1 / (6 * C_row)) = 1 / 6 := by field_simp [hC_row_pos.ne']
    linarith only [h1, h2]
  have ha_tenth : a ≤ 1 / 10 := ha_a1.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hgap_ge : c₀ * d ≤ gap (unif K) := (hbody n hn K hK (hd_le_a.trans ha_δ₀)).2.1
  have hrf_n : ∀ M : Frame n,
      c_rf * min 1 (⨅ S : {S : Frame n // signedPermutation S},
        rowNormSum (LinearMap.toMatrix' (M.toLinearMap - S.val.toLinearMap))) ≤
        tv (unif (cube n)) (unif (M '' cube n)) := fun M => (hrf n hn M).1
  obtain ⟨M₁, B, hB_eq, htv_M₁, hrow_B, _, _, htr_est⟩ :=
    exists_good_parallelepiped hn hK hsub hc_rf hrf_n ha_pos ha_rf ha_frob ha_tenth
  have hfB_le : frob B ≤ C_row * a := (frob_le_rowNormSum B).trans hrow_B
  have hfB_sixth : frob B ≤ 1 / 6 := hfB_le.trans ha_frob
  have hdiag_B : ∀ i : Fin n, |B i i| ≤ 1 / 4 := fun i => by
    have h1 : |B i i| ≤ frob B := by
      have hsq : (B i i) ^ 2 ≤ frobSq B := by
        unfold frobSq
        exact le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (B i j)) (Finset.mem_univ i))
          (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg (B k j))
            (Finset.mem_univ i))
      rw [← sq_abs, ← frob_sq] at hsq
      nlinarith only [hsq, abs_nonneg (B i i), frob_nonneg B]
    linarith only [h1, hfB_sixth]
  have hunion_le : (cubeProb n).real (⋃ i : Fin n, escapeSet B i) ≤ 2 * d := by
    rw [hB_eq]
    exact (escapeProb_union_le_tv hK.toConvexBody hsub M₁).trans htv_M₁
  have htr_Ct : |(∑ i : Fin n, -B i i) - a| ≤ C_t * (d + a ^ 2) := by
    have h8 : 8 ≤ C_t := le_max_left _ _
    have h5 : 1 + 5 * C_row ^ 2 ≤ C_t := le_max_right _ _
    nlinarith only [htr_est, h8, h5, hd_nn, sq_nonneg a]
  obtain ⟨B₀, hdiff_frobSq, hB₀_sym_sq, hu_tr⟩ :=
    exists_trunc_matrix hn ha_nn (by linarith only [ha_tenth]) hd_nn hd_le_a hC_row_pos.le hC_t_pos.le
      hrow_B hdiag_B hunion_le htr_Ct
  set u_sum : ℝ := ∑ i : Fin n, max 0 (-B i i)
  have hu_sum_nn : 0 ≤ u_sum := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hp_half : 1 / 2 ≤ p := by
    have ha_def : a = 1 - p := rfl
    linarith only [ha_def, ha_tenth]
  have hcov_diff : frob ((3 : ℝ) • cov (unif K) - (1 + B) * (1 + B)ᵀ) ≤ 100 * d ^ ((3 : ℝ) / 4) := by
    have h := cov_diff_frob_le hK hsub M₁ hd_nn hp_half (by rw [← hB_eq]; linarith only [hfB_sixth]) htv_M₁
    simpa only [← hB_eq] using h
  obtain ⟨hfM_half, hM_sq_bound, hM_cub_bound⟩ :=
    frob_sub_one_bounds ha_nn ha_tenth hd_nn hd_le_a hc₀ hC_row_pos hC_u_pos hC_diff_pos
      hC_E_pos hC_B_pos hC_M_pos hε_pos hu_sum_nn rfl rfl rfl rfl
      (ha_a2.trans (min_le_left _ _)) (ha_a2.trans (min_le_right _ _))
      (ha_a3.trans (min_le_left _ _)) (ha_a3.trans (min_le_right _ _))
      hfB_le hdiff_frobSq hB₀_sym_sq hu_tr hcov_diff
  have hM_sq_bound' : frobSq ((3 : ℝ) • cov (unif K) - 1) ≤
      6 * a ^ 2 + (c₀ / 2) * d + (2 * C_3) * a ^ 3 := by
    have hC3 : 2 * C_3 =
        12 * C_u + 6 * C_u ^ 2 + 4 * C_B * C_E * (1 / (4 * ε) + 1 / ε ^ 3 + 1) + 6 * C_E ^ 2 := by
      dsimp only [C_3]; ring
    rw [hC3]; exact hM_sq_bound
  have hbase := trace_lower_of_frob_bounds hK hsub hc₀ ha_nn ha_lt1 hp_pos hp_half hp_le1 hd_nn
    hgap_ge hfM_half hM_sq_bound' hM_cub_bound
  change 2 * a - 4 * a ^ 2 + c_out * d - C_small * a ^ 3 ≤ missingTrace K at hbase
  have hC_a3 : C_small * a ^ 3 ≤ C_out * a ^ 3 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ha_nn 3)
  linarith only [hbase, hC_a3]

end CubeTV.Proofs.SecondTerm
