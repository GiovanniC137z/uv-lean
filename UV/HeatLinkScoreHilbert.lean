import UV.HeatLinkScoreLift

/-! Represent the score as a linear map into the L² space of the very same normalized photon measure, with the weak-charge operator bound. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.HeatBulk.Variation
variable {a m R : ℝ}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
open ContinuousLinearMap

def readingScore (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (m e : ℝ) (x : Input) :
    (Volume.density hr hR ha m e).law.H :=
  (score_lp (m:=m) hr hR ha e x (UV.PhotonLimit.slot_sum x).summable).toLp _

theorem reading_ae (x : Input) :
    (readingScore hr hR ha m e x : Sample → ℝ) =ᵐ[(Volume.density hr hR ha m e).lawMeasure]
      score hr ha m e x := MemLp.coeFn_toLp _

def readingMap (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ) :
    Input →ₗ[ℝ] (Volume.density hr hR ha m e).law.H where
  toFun := readingScore hr hR ha m e
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [reading_ae (m:=m) hr hR ha e (u+v),
      reading_ae (m:=m) hr hR ha e u,reading_ae (m:=m) hr hR ha e v,
      add_ae hr hR ha hm e u v,
      Lp.coeFn_add (readingScore hr hR ha m e u) (readingScore hr hR ha m e v)]
      with x r p q s t
    rw [r,t,Pi.add_apply,p,q,s]
  map_smul' c u := by
    rw [RingHom.id_apply]
    refine Lp.ext ?_
    filter_upwards [reading_ae (m:=m) hr hR ha e (c • u),reading_ae (m:=m) hr hR ha e u,
      smul_ae (m:=m) hr hR ha e u c,Lp.coeFn_smul c (readingScore hr hR ha m e u)]
      with x r p s t
    rw [r,t,Pi.smul_apply,smul_eq_mul,p,s]

theorem reading_square (x : Input) :
    ‖readingScore hr hR ha m e x‖^2 =
      ∫ z, score hr ha m e x z ^2 ∂(Volume.density hr hR ha m e).lawMeasure := by
  rw [(Volume.density hr hR ha m e).law.l2]
  exact integral_congr_ae ((reading_ae hr hR ha e x).mono fun _ h => congrArg (·^2) h)

def instrument (w : weak a hm e < 1) :
    Input →L[ℝ] (Volume.density hr hR ha m e).law.H :=
  (readingMap hr hR ha hm e).mkContinuous (√(sharp (weak a hm e))) fun x => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (sharp_nn w)]
    change ‖readingScore hr hR ha m e x‖^2 ≤ _
    rw [reading_square]
    have y := (score_variance hr hR ha hm e x (UV.PhotonLimit.slot_sum x).summable w).2
    rw [show free x = ‖x‖^2 from (UV.PhotonLimit.slot_sum x).tsum_eq] at y
    exact y


end UV.HeatBulk.Score
