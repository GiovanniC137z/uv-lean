import UV.ZeroMeasuredDepth
import UV.ZeroGibbs

/-! Absolute integrability and subtraction on the single product law.
The deleted determinant has zero correlation with each centered
observable of the removed coordinates. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

variable (μ : Measure DepthPoint) [IsProbabilityMeasure μ] {κ m : ℝ}
  (hμ : RapidDepth μ) (hκ : 0 < κ) (hm : 0 < m) (s e : ℝ)

def average (κ m s e : ℝ) (g : Sample → ℝ) :=
  ∫ y, g y.2 * gibbs D κ m s e y ∂μ.prod (commonGaussian 4)

def partition (κ m s e : ℝ) := ∫ y, gibbs D κ m s e y ∂μ.prod (commonGaussian 4)

include hμ hκ hm

omit [IsProbabilityMeasure μ] in
theorem gibbs_integrable :
    Integrable (gibbs D κ m s e) (μ.prod (commonGaussian 4)) := by
  obtain ⟨B,hB,h⟩ := gibbs_bound D hκ hm s e
  have hi : Integrable (fun r : DepthPoint => exp (B/r.val^2)) μ := by
    simpa only [pow_zero,mul_one] using hμ B hB 0
  exact (hi.comp_fst _).mono' (gibbs_meas D hκ hm s e).aestronglyMeasurable
    (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (h y.1 y.2))

theorem partition_pos : 0 < partition D μ κ m s e := by
  let f := gibbs D κ m s e
  have hp (y : DepthPoint × Sample) : 0 < f y := (gibbs_real D hκ hm s e y.1 y.2).1
  apply (integral_pos_iff_support_of_nonneg (fun y => (hp y).le)
    (gibbs_integrable D μ hμ hκ hm s e)).mpr
  have he : Function.support f = univ := Set.eq_univ_of_forall fun y => (hp y).ne'
  rw [he,measure_univ]
  exact zero_lt_one

variable {g : Sample → ℝ} (hg : Integrable g (commonGaussian 4))

include hg

theorem observable_integrable (T : Sample → Sample) (ht : Measurable T) :
    Integrable (fun y : DepthPoint × Sample =>
      g y.2 * gibbs D κ m s e (y.1,T y.2)) (μ.prod (commonGaussian 4)) := by
  obtain ⟨B,hB,h⟩ := gibbs_bound D hκ hm s e
  have hi : Integrable (fun r : DepthPoint => exp (B/r.val^2)) μ := by
    simpa only [pow_zero,mul_one] using hμ B hB 0
  apply (hi.mul_prod hg.norm).mono'
  · exact (hg.comp_snd μ).aestronglyMeasurable.mul ((gibbs_meas D hκ hm s e).comp
      (measurable_fst.prodMk (ht.comp measurable_snd))).aestronglyMeasurable
  filter_upwards with y
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).le.trans (h _ _)) (norm_nonneg _)

theorem centered_subtraction (S : Finset MeanZeroMode) (mg : Measurable g)
    (hs : ∀ X, g (mask (blocks S) X) = g X) (hz : (∫ X, g X ∂commonGaussian 4) = 0) :
    let G := fun y : DepthPoint × Sample =>
      g y.2 * (gibbs D κ m s e y-gibbs D κ m s e (y.1,remove S y.2))
    Integrable G (μ.prod (commonGaussian 4)) ∧
      average D μ κ m s e g = ∫ y, G y ∂μ.prod (commonGaussian 4) := by
  let A := fun y : DepthPoint × Sample => g y.2 * gibbs D κ m s e y
  let B := fun y : DepthPoint × Sample => g y.2 * gibbs D κ m s e (y.1,remove S y.2)
  have ha : Integrable A (μ.prod (commonGaussian 4)) :=
    observable_integrable D μ hμ hκ hm s e hg id measurable_id
  have hb : Integrable B (μ.prod (commonGaussian 4)) :=
    observable_integrable D μ hμ hκ hm s e hg _ (remove_meas S)
  have innerZero (r : DepthPoint) : (∫ X, B (r,X) ∂commonGaussian 4) = 0 :=
    independent_average S mg (f:=fun X => gibbs D κ m s e (r,X))
      ((gibbs_meas D hκ hm s e).comp (measurable_const.prodMk measurable_id)) hs hz
  have h : ∫ y, B y ∂μ.prod (commonGaussian 4) = 0 := by
    rw [integral_prod _ hb]
    simp only [innerZero,integral_zero]
  intro G
  have he : G = A - B := funext fun y => mul_sub ..
  rw [he,integral_sub' ha hb,h,sub_zero]
  exact ⟨ha.sub hb,rfl⟩

end UV.RelativeSoft.FlatPhoton