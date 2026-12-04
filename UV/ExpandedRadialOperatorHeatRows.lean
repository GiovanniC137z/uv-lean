import UV.ExpandedRadialOperatorHeatSeries
import UV.ExpandedRadialOperatorHeatSemigroup

/-! Actual L² heat rows are constructed from the literal radial spectral
coefficients. Their squared norms equal the diagonal series, and their
pairings with every basis vector represent the corresponding heat
column. These identifications are proved rather than supplied as
assumptions to the Hilbert–Schmidt calculation. -/

noncomputable section

open MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace UV.ExpandedRadialOperator

def heatRowCoefficient {ι : Type*} (c : ℝ)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ) (t r : ℝ) (i : ι) : ℂ :=
  (Real.exp (-(t*(e i)⁻¹)) * greenEigenmode c (e i) (b i) r : ℝ)

theorem heatRowCoefficient_norm_sq {ι : Type*} (c : ℝ)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ) (t r : ℝ) (i : ι) :
    ‖heatRowCoefficient c b e t r i‖^2 =
      Real.exp (-((2*t)*(e i)⁻¹)) * (greenEigenmode c (e i) (b i) r)^2 := by
  have h : (Real.exp (-(t*(e i)⁻¹)))^2 = Real.exp (-((2*t)*(e i)⁻¹)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [heatRowCoefficient, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, h]

def heatRowSequence {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ℓ²(ι, ℂ) :=
  ⟨heatRowCoefficient c b e t r, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, heatRowCoefficient_norm_sq] using
      actual_heat_diagonal_summable hc b e he (mul_pos (by norm_num) ht) r)⟩

def complexHeatRow {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ComplexRadialL2 :=
  (complexRadialBasis b).repr.symm (heatRowSequence hc b e he ht r)

theorem complexHeatRow_repr {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (r : ℝ) (i : ι) :
    (complexRadialBasis b).repr (complexHeatRow hc b e he ht r) i =
      heatRowCoefficient c b e t r i := by
  rw [complexHeatRow, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem complexHeatRow_inner {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (r : ℝ) (i : ι) :
    ⟪complexHeatRow hc b e he ht r, complexRadialBasis b i⟫_ℂ =
      heatRowCoefficient c b e t r i := by
  rw [← inner_conj_symm (complexHeatRow hc b e he ht r) (complexRadialBasis b i),
    ← (complexRadialBasis b).repr_apply_apply, complexHeatRow_repr]
  exact Complex.conj_ofReal _

theorem complexHeatRow_norm_sq {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ‖complexHeatRow hc b e he ht r‖^2 = spectralHeatDiagonal c b e (2*t) r := by
  rw [← (complexRadialBasis b).repr.norm_map]
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    ((complexRadialBasis b).repr (complexHeatRow hc b e he ht r))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h]
  simp only [complexHeatRow_repr, heatRowCoefficient_norm_sq, spectralHeatDiagonal]

theorem complexRadialHeat_column_coe {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (i : ι) :
    ∀ᵐ r ∂radialMeasure,
      complexRadialHeat hc b e he t (complexRadialBasis b i) r =
        ⟪complexHeatRow hc b e he ht r, complexRadialBasis b i⟫_ℂ := by
  have hp := greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  have hcol : complexRadialHeat hc b e he t (complexRadialBasis b i) =
      (Real.exp (-(t*(e i)⁻¹)) : ℂ) • complexRadialBasis b i := by
    simpa only [complexRadialBasis_apply] using complexRadialHeat_on_mode hc b e he ht.le i
  filter_upwards [Lp.coeFn_smul (Real.exp (-(t*(e i)⁻¹)) : ℂ) (complexRadialBasis b i),
    complexEmbed_coe (b i), greenEigenmode_coe hc hp.ne' (b i) (he i)] with r hs hcplx hm
  rw [hcol, hs, Pi.smul_apply, complexHeatRow_inner]
  change (Real.exp (-(t*(e i)⁻¹)) : ℂ) * complexRadialBasis b i r = _
  rw [complexRadialBasis_apply, hcplx, hm]
  simp only [heatRowCoefficient, Complex.ofReal_mul]

end UV.ExpandedRadialOperator
