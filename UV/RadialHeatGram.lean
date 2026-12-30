import UV.ExpandedRadialHeatKernel

/-! Split the spectral multiplier before taking the Green-row pairing.
This is a pointwise Gram identity also for the neutral heat kernel. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel

variable {ι : Type*} (d : RadialHeatData ι)

def heatColumn {t : ℝ} (ht : 0<t) (r : ℝ) : RealRadialL2 :=
  powerHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
    (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 1 ht (d.row r)

theorem split {t u : ℝ} (ht : 0<t) (hu : 0<u) (r s : ℝ) :
    d.heatKernel (t+u) r s = ⟪heatColumn d ht r, heatColumn d hu s⟫ := by
  rw [RadialHeatData.heatKernel,powerHeatFunction,dif_pos (add_pos ht hu),
    ←(d.basis.hasSum_inner_mul_inner _ _).tsum_eq,
    ←(d.basis.hasSum_inner_mul_inner (heatColumn d ht r) (heatColumn d hu s)).tsum_eq]
  apply tsum_congr
  intro i
  rw [real_inner_comm (d.basis i) (d.row r),
    real_inner_comm (d.basis i) (heatColumn d ht r)]
  simp only [←d.basis.repr_apply_apply,heatColumn,powerHeat_repr,add_mul,neg_add,Real.exp_add]
  ring

theorem gram {t : ℝ} (ht : 0<t) (r s : ℝ) :
    d.heatKernel t r s = ⟪heatColumn d (half_pos ht) r,heatColumn d (half_pos ht) s⟫ := by
  simpa only [add_halves] using split d (half_pos ht) (half_pos ht) r s

theorem symmetry {t : ℝ} (ht : 0<t) (r s : ℝ) :
    d.heatKernel t r s = d.heatKernel t s r := by
  rw [gram d ht,gram d ht s,real_inner_comm]

theorem heat_cauchy {t : ℝ} (ht : 0<t) (r s : ℝ) :
    |d.heatKernel t r s| ≤ √(d.heatKernel t r r * d.heatKernel t s s) := by
  rw [gram d ht r s,gram d ht r r,gram d ht s s,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,←mul_pow,
    sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)),←Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

theorem heatColumn_coe {t : ℝ} (ht : 0<t) (r : ℝ) :
    ∀ᵐ s ∂radialMeasure, heatColumn d ht r s = d.heatKernel t r s := by
  let P := powerHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
    (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 2 ht
  have he : heatColumn d ht r = d.green (P (d.row r)) := by
    apply d.basis.repr.injective
    apply lp.ext
    funext i
    unfold heatColumn P
    rw [green_basis_coeff d.basis d.eigenvalue d.green d.green_symmetric d.eigenvector,
      powerHeat_repr,powerHeat_repr]
    field_simp [(d.eigenvalue_pos i).ne']
  rw [he]
  filter_upwards [kernelOperator_coe d.kernel d.bound d.measurable d.bounded
    (P (d.row r))] with s h
  rw [RadialHeatData.green,h,←kernelRow_pair d.kernel d.bound d.measurable d.bounded,
    symmetry d ht r s,RadialHeatData.heatKernel,powerHeatFunction,dif_pos ht]
  rfl

theorem compose {t u : ℝ} (ht : 0<t) (hu : 0<u) (r s : ℝ) :
    d.heatKernel (t+u) r s =
    ∫ x, d.heatKernel t r x * d.heatKernel u x s ∂radialMeasure := by
  rw [split d ht hu,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heatColumn_coe d ht r,heatColumn_coe d hu s] with x hx hy
  rw [hx,hy,symmetry d hu x s]
  simp [mul_comm]

theorem heatColumn_continuous {t : ℝ} (ht : 0<t) :
    Continuous (heatColumn d ht) :=
  Continuous.comp (ContinuousLinearMap.continuous _)
    (kernelRow_continuous d.kernel d.bound d.measurable d.bounded d.continuous_left)

theorem realization {t : ℝ} (ht : 0<t) (f : RealRadialL2) (r : ℝ) :
    ⟪heatColumn d ht r,f⟫ = ∫ x, d.heatKernel t r x * f x ∂radialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heatColumn_coe d ht r] with s hs
  simp [hs,mul_comm]

end UV.ChargedSurvival
