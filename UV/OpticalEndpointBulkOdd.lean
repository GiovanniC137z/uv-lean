import UV.OpticalEndpointBulkPacket
import UV.CompletionRootMagneticPlancherel

/-! Odd extension doubles the squared norm. This is the input to full-line Plancherel in the cycles convention. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.OpticalBulk
open scoped FourierTransform SchwartzMap
namespace NormalPacket
variable (H : NormalPacket)

def antisymmetric (y : ℝ) : ℂ := ↑(H.h y-H.h (-y))

theorem odd_compact : HasCompactSupport H.antisymmetric :=
  (H.compact.sub (H.compact.comp_homeomorph (Homeomorph.neg ℝ))).comp_left Complex.ofReal_zero

theorem odd_smooth : ContDiff ℝ ∞ H.antisymmetric :=
  Complex.ofRealCLM.contDiff.comp (H.smooth.sub (H.smooth.comp contDiff_id.neg))

def oddSchwartz : 𝓢(ℝ,ℂ) := H.odd_compact.toSchwartzMap H.odd_smooth

theorem reflect_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ→E) :
    (∫ y : ℝ,f (-y))=∫ y,f y := by
  simpa using Measure.integral_comp_mul_left f (-1)

theorem odd_mass : (∫ y : ℝ,‖H.oddSchwartz y‖^2)=2 := by
  have h (y : ℝ) : ‖H.oddSchwartz y‖^2 = H.h y^2+H.h (-y)^2 := by
    change ‖((H.h y-H.h (-y):ℝ):ℂ)‖^2=_
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rcases le_total y 0 with hy|hy
    · simp [H.left y hy]
    · simp [H.left (-y) (neg_nonpos.mpr hy)]
  have a:=reflect_integral (fun y=>H.h y^2)
  rw [H.unit] at a
  simp_rw [h]
  rw [integral_add (Integrable.of_integral_ne_zero (H.unit.trans_ne one_ne_zero))
    (Integrable.of_integral_ne_zero (a.trans_ne one_ne_zero)),H.unit,a]
  norm_num

end NormalPacket

end UV.OpticalMoment
