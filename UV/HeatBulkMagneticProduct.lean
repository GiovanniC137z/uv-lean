import UV.HeatBulkMagneticBump

/-! A fixed spatial window and a freely varying time window define compact real product amplitudes in four dimensions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)

def tensor (u:Window ℝ) (g:Window S):Window V where
  val p:=u.val (resolve p).1*g.val (resolve p).2
  smooth:= (u.smooth.comp resolve.contDiff.fst).mul (g.smooth.comp resolve.contDiff.snd)
  compact:=by
    have h:HasCompactSupport (fun z:Event=>u.val z.1*g.val z.2):=by
      apply HasCompactSupport.intro (IsCompact.prod u.compact g.compact)
      intro z hz
      by_contra b
      have t:=mul_ne_zero_iff.mp b
      exact hz ⟨subset_tsupport _ t.1,subset_tsupport _ t.2⟩
    exact h.comp_homeomorph resolve.toHomeomorph
  even p:=by simp only [map_neg,Prod.fst_neg,Prod.snd_neg,u.even,g.even]
theorem tensor_read (u:Window ℝ) (g:Window S):
    (tensor u g).val (join q k)=u.val q*g.val k:=by
  change u.val (split (join q k)).1*g.val (split (join q k)).2=_
  rw [split_join]

end Magnetic
end Volume
end UV.HeatBulk
