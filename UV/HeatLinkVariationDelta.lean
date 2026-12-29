import UV.HeatLinkVariationMaxwell
import UV.HeatBulkDensity

/-! Identify the actual central difference on the projected source. At zero field, charge and variation parameter multiply on each oriented link. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {b : Frame}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
  (u : Sample) (hu : Summable fun i => u i ^ 2)

def stencil (hr : 0 < R) (ha : 0 < a) (m e : ℝ) (u : Sample)
    (t : ℝ) (s : Finset MeanZeroMode) (X : Sample) :=
  delta (logProjected hr ha e m (fun i : s => i.val)) (cut s X) (cut s (raw u)) t

def actualDiff (hr : 0 < R) (ha : 0 < a) (m e : ℝ) (u : Sample) (t : ℝ) (X : Sample) :=
  difference (realField hr ha X) (read hr ha u) e ha m t

def vacuumDiff (ha : 0 < a) (m e : ℝ) (t : ℝ) (B : Connection b) :=
  logAt ha (e*t) m B + logAt ha (e* -t) m B - 2 * logAt ha 0 m B

variable {I : Type} [Fintype I] (k : I → MeanZeroMode) (X w : Slots I → ℝ)
include hR

theorem link (t : ℝ) :
    logProjected hr ha e m k (X+t • w) =
      potential (finiteField hr a k X) (finiteField hr a k w) e ha m t := by
  apply Charge.move (d:=0) (period_gap hr hR)
  intro x
  simp only [add_zero,finite_add,Volume.scale,shift]

theorem delta_eq (t : ℝ) :
    delta (logProjected hr ha e m k) X w t =
      difference (finiteField hr a k X) (finiteField hr a k w) e ha m t := by
  have z := link (m:=m) hr hR ha e k X w 0
  rw [zero_smul,add_zero] at z
  rw [delta,difference,link hr hR ha e k X w,sub_eq_add_neg X,←neg_smul,
    link hr hR ha e k X w,z]

theorem at_zero (t : ℝ) :
    delta (logProjected hr ha e m k) 0 w t = vacuumDiff ha m e t (finiteField hr a k w) := by
  have z (r : ℝ) : logProjected hr ha e m k (r • w) =
      logAt ha (e*r) m (finiteField hr a k w) :=
    Charge.rescale (period_gap hr hR) ha e m r (Volume.scale hr k w r)
  have f := z 0
  rw [zero_smul,mul_zero] at f
  rw [delta,vacuumDiff,zero_add,zero_sub,←neg_smul,z,z,f]

theorem stencil_meas (t : ℝ) (s : Finset MeanZeroMode) :
    Measurable (stencil hr ha m e u t s) := by
  have h : Continuous (fun x => delta (logProjected hr ha e m (fun i : s => i.val)) x
      (cut s (raw u)) t) := by
    have := projected_cont hr hR ha e (fun i : s => i.val) m
    unfold delta
    fun_prop
  exact h.measurable.comp (cut_law s).measurable

include hu

theorem stencil_limit (t : ℝ) :
    ∀ᵐ X ∂commonGaussian 4,Tendsto (fun s => stencil hr ha m e u t s X) atTop
      (𝓝 (actualDiff hr ha m e u t X)) := by
  filter_upwards [regular_ae] with X hx
  apply (difference_limit (physical_limit hr ha X hx) (cut_limit hr ha u hu)
    (period_gap hr hR) e m ha t).congr
  exact fun s => (delta_eq hr hR ha e (fun i : s => i.val) (cut s X) (cut s (raw u)) t).symm

theorem stencil_size (t : ℝ) (s : Finset MeanZeroMode) (X : Sample) :
    ‖stencil hr ha m e u t s X‖ ≤ weak a hm e * filtered a R u * t^2 := by
  rw [stencil,Real.norm_eq_abs,delta_eq hr hR]
  exact panels hr hR ha hm e u hu (truncated hr a s X) s t


end UV.HeatBulk.Variation
