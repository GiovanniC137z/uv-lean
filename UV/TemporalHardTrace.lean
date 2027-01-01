import UV.NextTemporalBasis
import UV.RevisionGaussExchange
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! Oriented temporal traces in the fixed sector-plane carrier chart.
The two Dirac symbol eigenvalues may have different magnitudes. Both characters
are covered, with no simplicity or commutation assumption on the two
Hermitian symbols. -/
noncomputable section
open Complex Matrix MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator
namespace UV.TemporalHard
variable {d : ℕ} {A B : TemporalMatrix d}

def hsSq (Q : TemporalMatrix d) : ℝ := (Q * Qᴴ).trace.re

theorem hsSq_entries (Q : TemporalMatrix d) :
    hsSq Q = ∑ i, ∑ j, ‖Q i j‖ ^ 2 := by
  simp only [hsSq, trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private theorem energy_le (h : A.IsHermitian) (i : Fin d) : |h.eigenvalues i| ≤ ‖A‖ := by
  letI : Nonempty (Fin d) := ⟨i⟩
  have hmem : (h.eigenvalues i : ℂ) ∈ spectrum ℂ A := by
    rw [h.spectrum_eq_image_range]
    exact ⟨_, ⟨i,rfl⟩, rfl⟩
  simpa using spectrum.norm_le_norm_of_mem hmem

def ratio (u a : ℝ) : ℂ := I * u * (I * u + a)⁻¹

private theorem ratio_bounds (a : ℝ) {u : ℝ} (hu : 0 < |u|) :
    ‖ratio u a‖ ≤ 1 ∧ ‖ratio u a - 1‖ ≤ |a| / |u| := by
  have h : |u| ≤ ‖I * (u : ℂ) + a‖ := by
    simpa using Complex.abs_im_le_norm (I * (u : ℂ) + a)
  have h0 := hu.trans_le h
  unfold ratio
  rw [← div_eq_mul_inv, norm_div, norm_mul, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  refine ⟨(div_le_one h0).mpr h, ?_⟩
  rw [div_sub_one (norm_pos_iff.mp h0), sub_add_cancel_left, norm_div, norm_neg,
    Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hu h

private theorem ratio_pair (hA : A.IsHermitian) (hB : B.IsHermitian)
    {u v L : ℝ} (hL : 0 < L) (hu : L ≤ |u|) (hv : L ≤ |v|)
    (hl : 2 * (‖A‖ + ‖B‖) ≤ L) (i j : Fin d) :
    1 / 2 ≤ (ratio v (hA.eigenvalues i) * ratio u (hB.eigenvalues j)).re := by
  let x := ratio v (hA.eigenvalues i)
  let y := ratio u (hB.eigenvalues j)
  obtain ⟨_,h1⟩ := ratio_bounds (hA.eigenvalues i) (hL.trans_le hv)
  obtain ⟨h2,h3⟩ := ratio_bounds (hB.eigenvalues j) (hL.trans_le hu)
  have bound : ‖x * y - 1‖ ≤ 1 / 2 := by
    calc
      _ = ‖(x - 1) * y + (y - 1)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ = ‖x - 1‖ * ‖y‖ + ‖y - 1‖ := by rw [norm_mul]
      _ ≤ ‖A‖ / L + ‖B‖ / L := by
        refine add_le_add ?_ (h3.trans (by gcongr; exact energy_le hB j))
        exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans
          (h1.trans (by gcongr; exact energy_le hA i))
      _ ≤ _ := by rw [← add_div, div_le_iff₀ hL]; linarith
  have ha := (neg_le_abs _).trans ((Complex.abs_re_le_norm (x*y-1)).trans bound)
  rw [Complex.sub_re, Complex.one_re] at ha
  change 1 / 2 ≤ (x*y).re
  linarith

private theorem diag_resolvent (hA : A.IsHermitian) {u : ℝ} (hu : u ≠ 0) :
    temporalBasis hA.eigenvectorUnitary (furtherTemporalResolvent A (I * u)) =
      temporalDiagonalResolvent hA.eigenvalues (I * u) := by
  rw [temporalBasis_resolvent _ hA (by simpa using hu)]
  have hd : temporalBasis hA.eigenvectorUnitary A =
      diagonal (fun i => (hA.eigenvalues i : ℂ)) := hA.star_mul_self_mul_eq_diagonal
  rw [hd, furtherTemporalResolvent, temporalDiagonalResolvent_inverse]
  · congr 1
    unfold furtherTemporalPencil
    ext i j
    by_cases h : i = j <;> simp [h]
  · intro i he
    exact hu (by simpa using congrArg Complex.im he)

private def cross (U V : TemporalUnitary d) (X : TemporalMatrix d) : TemporalMatrix d :=
  (U : TemporalMatrix d)ᴴ * X * (V : TemporalMatrix d)

private theorem cross_mul (U V W : TemporalUnitary d) (X Y : TemporalMatrix d) :
    cross U W (X * Y) = cross U V X * cross V W Y := by
  have hV : (V : TemporalMatrix d) * (V : TemporalMatrix d)ᴴ = 1 := unitary.coe_mul_star_self V
  unfold cross
  simp only [mul_assoc]
  rw [← mul_assoc (V : TemporalMatrix d) _, hV, one_mul]

private theorem cross_star (U V : TemporalUnitary d) (X : TemporalMatrix d) :
    cross V U Xᴴ = (cross U V X)ᴴ := by
  simp [cross, mul_assoc]

private theorem cross_trace (U : TemporalUnitary d) (X : TemporalMatrix d) :
    (cross U U X).trace = X.trace := temporalBasis_trace U X

private theorem cross_hsSq (U V : TemporalUnitary d) (X : TemporalMatrix d) :
    hsSq (cross U V X) = hsSq X := by
  rw [hsSq, ← cross_star, ← cross_mul, cross_trace, hsSq]

def oriented (A B Q : TemporalMatrix d) (u v : ℝ) : ℂ :=
  (furtherTemporalResolvent A (I*v) * Q * furtherTemporalResolvent B (I*u) * Qᴴ).trace

theorem spectral_trace (hA : A.IsHermitian) (hB : B.IsHermitian) (Q : TemporalMatrix d)
    {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    let W := (hA.eigenvectorUnitary : TemporalMatrix d)ᴴ * Q * (hB.eigenvectorUnitary : TemporalMatrix d)
    (-(u : ℂ)*v * oriented A B Q u v).re =
      ∑ i, ∑ j, (ratio v (hA.eigenvalues i) * ratio u (hB.eigenvalues j)).re * ‖W i j‖^2 := by
  let U : TemporalUnitary d := hA.eigenvectorUnitary
  let V : TemporalUnitary d := hB.eigenvectorUnitary
  have ha : cross U U (furtherTemporalResolvent A (I*v)) = _ := diag_resolvent hA hv
  have hb : cross V V (furtherTemporalResolvent B (I*u)) = _ := diag_resolvent hB hu
  dsimp only
  rw [oriented, ← cross_trace U, cross_mul U V U, cross_mul U V V,
    cross_mul U U V, cross_star, ha, hb]
  simp only [trace, Matrix.diag_apply, Matrix.mul_apply, temporalDiagonalResolvent,
    diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_zero, Finset.sum_ite_eq', conjTranspose_apply, Finset.mul_sum, re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  let w := cross U V Q i j
  let a := (I * (v : ℂ) + hA.eigenvalues i)⁻¹
  let b := (I * (u : ℂ) + hB.eigenvalues j)⁻¹
  have eq : -(u : ℂ)*v * (a*w*b*star w) =
      (I*v*a * (I*u*b)) * (w * star w) := by
    calc
      _ = I^2 * (u:ℂ)*v * (a*w*b*star w) := by rw [I_sq]; ring
      _ = _ := by ring
  rw [eq, Complex.star_def, Complex.mul_conj, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, sub_zero, Complex.normSq_eq_norm_sq]
  rfl

/-- On either side of the imaginary axis, the real part of the scaled
oriented trace controls half the entire squared Hilbert–Schmidt norm. -/
theorem hard_trace (hA : A.IsHermitian) (hB : B.IsHermitian) (Q : TemporalMatrix d)
    {u v L : ℝ} (hL : 0 < L) (hu : L ≤ |u|) (hv : L ≤ |v|)
    (hl : 2 * (‖A‖ + ‖B‖) ≤ L) :
    hsSq Q / 2 ≤ (-(u : ℂ)*v * oriented A B Q u v).re := by
  rw [spectral_trace hA hB Q (abs_pos.mp (hL.trans_le hu)) (abs_pos.mp (hL.trans_le hv))]
  conv_lhs =>
    rw [← cross_hsSq hA.eigenvectorUnitary hB.eigenvectorUnitary Q, hsSq_entries,
      Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using ratio_pair hA hB hL hu hv hl i j) (sq_nonneg _)

theorem hard_same_frequency (hA : A.IsHermitian) (hB : B.IsHermitian) (Q : TemporalMatrix d)
    {u μ : ℝ} (hm : 0 < μ) (hu : 2 * (μ + ‖B‖ + ‖A‖) ≤ |u|) :
    hsSq Q / 2 ≤ (-((u : ℂ)^2) * oriented A B Q u u).re := by
  rw [sq, ← neg_mul]
  exact hard_trace hA hB Q (L := 2 * (μ + ‖B‖ + ‖A‖)) (by positivity) hu hu (by linarith)

theorem hard_independent (hA : A.IsHermitian) (hB : B.IsHermitian) (Q : TemporalMatrix d)
    {u v : ℝ} (hu : 4 * (1 + ‖B‖ + ‖A‖) ≤ u) (hv : 4 * (1 + ‖B‖ + ‖A‖) ≤ v) :
    hsSq Q / 2 ≤ (-(u : ℂ)*v * oriented A B Q u v).re :=
  hard_trace hA hB Q (L := 4 * (1 + ‖B‖ + ‖A‖)) (by positivity)
    (hu.trans (le_abs_self u)) (hv.trans (le_abs_self v))
    (by linarith [norm_nonneg A, norm_nonneg B])

theorem hard_slice (hA : A.IsHermitian) (hB : B.IsHermitian) (Q : TemporalMatrix d)
    {μ : ℝ} (hm : 0 < μ) (hint : Integrable fun u : ℝ => oriented A B Q u u) :
    hsSq Q / (μ + ‖B‖ + ‖A‖) ≤ 16 * ∫ u : ℝ, ‖oriented A B Q u u‖ := by
  let L := μ + ‖B‖ + ‖A‖
  have hL : 0 < L := by unfold L; positivity
  let c := hsSq Q / (32 * L^2)
  let S := Ioc (2 * L) (4 * L)
  have hpt (u : ℝ) (hu : u ∈ S) : c ≤ ‖oriented A B Q u u‖ := by
    have ht := hard_same_frequency hA hB Q hm (hu.1.le.trans (le_abs_self u))
    have ht' := ht.trans (Complex.re_le_norm _)
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at ht'
    have hu0 : 0 ≤ u := (by positivity : 0 ≤ 2 * L).trans hu.1.le
    have ht'' := ht'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hu0 hu.2 2) (norm_nonneg _))
    unfold c
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hi : (∫ _u in S, c) ≤ ∫ u : ℝ, ‖oriented A B Q u u‖ :=
    (setIntegral_mono_on (integrableOn_const (C := c) (μ := volume) (s := S) measure_Ioc_lt_top.ne)
      hint.norm.integrableOn measurableSet_Ioc hpt).trans
      (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall
        fun _ => norm_nonneg _) hint.norm)
  rw [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul,
    max_eq_left (by linarith : 0 ≤ 4 * L - 2 * L)] at hi
  change hsSq Q / L ≤ _
  calc
    _ = 16 * ((4 * L - 2 * L) * c) := by unfold c; field_simp; ring
    _ ≤ _ := by gcongr

/-- Applies both to the continuous spatial integral and to counting measure
on a box. Only the oriented trace is assumed jointly absolutely integrable. -/
theorem density_hard {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    (A B Q : X → TemporalMatrix d) (hA : ∀ k, (A k).IsHermitian)
    (hB : ∀ k, (B k).IsHermitian) {μ : ℝ} (hm : 0 < μ)
    (hint : Integrable (fun p : X × ℝ => oriented (A p.1) (B p.1) (Q p.1) p.2 p.2)
      (ν.prod volume)) :
    (∫⁻ k, ENNReal.ofReal (hsSq (Q k) / (μ + ‖B k‖ + ‖A k‖)) ∂ν) < ⊤ := by
  have hi := hint.norm.integral_prod_left.const_mul (16 : ℝ)
  refine lt_of_le_of_lt ?_ ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral)
  apply lintegral_mono_ae
  filter_upwards [hint.prod_right_ae] with k hk
  exact ENNReal.ofReal_le_ofReal ((hard_slice (hA k) (hB k) (Q k) hm hk).trans
    (Real.le_norm_self _))

end UV.TemporalHard
