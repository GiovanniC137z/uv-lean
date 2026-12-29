import UV.HeatLinkScoreHilbert

/-! Bilinear identity for two independent real directions at arbitrary charge. The Hessian insertion is polarized before expectation, with the single normalized law. -/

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

variable (x y : Input)
def mixedH (hr : 0 < R) (ha : 0 < a) (m e : ℝ) (x y : Input) (z : Sample) :=
  (fieldHess hr ha m e (x+y : Input) z -
    fieldHess hr ha m e x z - fieldHess hr ha m e y z) / 2

theorem product :
    ⟪readingScore hr hR ha m e x,readingScore hr hR ha m e y⟫ =
      ∫ z, score hr ha m e x z * score hr ha m e y z
        ∂(Volume.density hr hR ha m e).lawMeasure := by
  rw [(Volume.density hr hR ha m e).law.pair]
  apply integral_congr_ae
  filter_upwards [reading_ae (m:=m) hr hR ha e x,reading_ae (m:=m) hr hR ha e y] with z hx hy
  rw [hx,hy]

def average (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (m e : ℝ) (x : Input) :=
  ∫ z, fieldHess hr ha m e x z ∂(Volume.density hr hR ha m e).lawMeasure

include hm

theorem mean_pair :
    (∫ z, mixedH hr ha m e x y z ∂(Volume.density hr hR ha m e).lawMeasure) =
      (average hr hR ha m e (x+y)-average hr hR ha m e x-average hr hR ha m e y)/2 := by
  have b (u : Input) := integrable_hessian hr hR ha hm e u (UV.PhotonLimit.slot_sum u).summable
  simp only [mixedH,average]
  rw [integral_div,integral_sub ((b (x+y)).sub' (b x)) (b y),integral_sub (b (x+y)) (b x)]

theorem diagonal :
    ‖photon hr hR ha m e x‖^2 = ‖x‖^2 + average hr hR ha m e x +
      ‖readingMap hr hR ha hm e x‖^2 := by
  rw [measured,exact_split hr hR ha hm e x (UV.PhotonLimit.slot_sum x).summable,
    show free x = ‖x‖^2 from (UV.PhotonLimit.slot_sum x).tsum_eq,←reading_square]
  rfl

omit hm in
theorem norm_cross {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    ‖u+v‖^2 = ‖u‖^2+‖v‖^2+2*⟪u,v⟫ := by
  rw [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm u v]
  ring

theorem mixed_covariance :
    ⟪photon hr hR ha m e x,photon hr hR ha m e y⟫ = ⟪x,y⟫ +
      (∫ z, mixedH hr ha m e x y z ∂(Volume.density hr hR ha m e).lawMeasure) +
      ∫ z, score hr ha m e x z * score hr ha m e y z
        ∂(Volume.density hr hR ha m e).lawMeasure := by
  rw [mean_pair hr hR ha hm,←product]
  have p := diagonal hr hR ha hm e (x+y)
  rw [map_add,map_add,norm_cross,norm_cross,norm_cross] at p
  change ⟪photon hr hR ha m e x,photon hr hR ha m e y⟫ = _ +
    ⟪readingMap hr hR ha hm e x,readingMap hr hR ha hm e y⟫
  linarith only [p,diagonal hr hR ha hm e x,diagonal hr hR ha hm e y]


end UV.HeatBulk.Score
