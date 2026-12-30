import UV.ChargedKernelSchur
import UV.ChargedDiagonalSharp

/-! Apply the weighted test to the actual heat row mass. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.SectorPlane.SlabKernel

variable {J : AngularCharge} (b : ChargedBasis J)

theorem flow_bound {t B : ℝ} (ht : 0<t) (hB : 0≤B) (W : ℝ → ℂ)
    (A : ComplexRadialL2 →L[ℂ] ComplexRadialL2)
    (hw : ∀ f, ∀ᵐ x ∂radialMeasure, A f x = W x * flow b t f x)
    (hs : ∀ x ∈ Ioc (0:ℝ) 1, ‖W x‖^2*survival (data b) t x ≤ B^2) : ‖A‖ ≤ B := by
  let d := data b
  obtain ⟨M,hM,hm⟩ := d.heatKernel_uniform ht
  let K : Bounded ℝ := {
    val := fun x y => (d.heatKernel t x y : ℂ)
    measurable := Complex.continuous_ofReal.measurable.comp (d.heatKernel_continuous ht).measurable
    bound := M
    nonneg := hM
    bounded := fun x y => by rw [Complex.norm_real]; exact hm x y }
  have hnorm {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) :
      ‖K.val x y‖ = d.heatKernel t x y :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (d.heatKernel_nonnegative ht x hx y hy))
  apply mass_schur K W A _ hB
  · intro x hx
    apply le_of_eq_of_le _ (hs x hx)
    congr 1
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => hnorm hx hy)
  · intro y hy
    apply le_of_eq_of_le _ (both b ht hy).1
    exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      (hnorm hx hy).trans (symmetry d ht _ _))
  intro f
  filter_upwards [hw f,flow_kernel b ht f] with x hx hv
  rw [hx,hv]

end UV.ChargedSurvival
