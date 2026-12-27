import UV.ZeroIndependentBlock
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The finite set of signed Maxwell modes includes all real
polarization slots. Its marginal has full support, independently
of the undeleted complement. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace



open ProbabilityTheory

theorem base_support : Measure.IsOpenPosMeasure sourceGaussianBase := by
  let f := fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2)) / Real.sqrt Real.pi)
  have hm : Measurable f := by unfold f; fun_prop
  have h : ∀ x : ℝ, f x ≠ 0 := by
    intro x
    exact (ENNReal.ofReal_pos.mpr (div_pos (exp_pos _) (sqrt_pos.mpr pi_pos))).ne'
  exact (withDensity_absolutelyContinuous' (μ:=volume) hm.aemeasurable (ae_of_all _ h)).isOpenPosMeasure

def extendMask (J : Finset (ModeSlot 4)) (x : J → ℝ) : Sample :=
  fun i => if hi : i ∈ J then x ⟨i,hi⟩ else 0

theorem extendMask_cont (J : Finset (ModeSlot 4)) : Continuous (extendMask J) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ J
  · simp only [extendMask,dif_pos h]; exact continuous_apply _
  · simp only [extendMask,dif_neg h]; exact continuous_const

theorem finite_mask_positive (S : Finset MeanZeroMode) (U : Set Sample) (hu : IsOpen U)
    (Z : Sample) (hz : mask (blocks S) Z ∈ U) :
    commonGaussian 4 (mask (blocks S) ⁻¹' U) ≠ 0 := by
  let J := S ×ˢ (Finset.univ : Finset (Fin 2 × Fin 4))
  let Q := extendMask J ⁻¹' U
  have hQ : IsOpen Q := hu.preimage (extendMask_cont J)
  have he (X : Sample) : extendMask J (J.restrict X) = mask (blocks S) X := by
    funext i
    by_cases h : i.1 ∈ S <;> simp [extendMask,J,Finset.restrict,mask,blocks,h]
  have hn : Q.Nonempty := ⟨J.restrict Z,show extendMask J (J.restrict Z) ∈ U by rwa [he]⟩
  let ν : Measure (J → ℝ) := Measure.pi fun _ => sourceGaussianBase
  letI := base_support
  have hp : MeasurePreserving J.restrict (commonGaussian 4) ν :=
    ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict _⟩
  rw [show mask (blocks S) ⁻¹' U = J.restrict ⁻¹' Q from Set.ext fun X => by
      change mask (blocks S) X ∈ U ↔ extendMask J (J.restrict X) ∈ U
      rw [he],
    ←Measure.map_apply hp.measurable hQ.measurableSet,hp.map_eq]
  exact hQ.measure_ne_zero ν hn

end UV.RelativeSoft.FlatPhoton