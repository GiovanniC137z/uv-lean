import UV.MovingSeamMaxCore

/-! Deterministic complex weights with magnitude at most one on the slab. Integration against a continuous radial observable is defined by the pathwise integration-by-parts identity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

structure CWeight (T : ℝ) where
  h : ℝ → ℂ
  d : ℝ → ℂ
  diff : ∀ t, HasDerivAt h (d t) t
  smooth : Continuous d
  bound : ∀ t ∈ Icc (0:ℝ) T, ‖h t‖ ≤ 1

namespace CWeight
variable (w : CWeight T) {u : ℝ → ℝ}

def realPart : Weight T where
  h t := (w.h t).re
  d t := (w.d t).re
  diff t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (w.diff t)
  smooth := Complex.continuous_re.comp w.smooth
  bound t ht := (Complex.abs_re_le_norm _).trans (w.bound t ht)

def imagPart : Weight T where
  h t := (w.h t).im
  d t := (w.d t).im
  diff t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (w.diff t)
  smooth := Complex.continuous_im.comp w.smooth
  bound t ht := (Complex.abs_im_le_norm _).trans (w.bound t ht)

theorem cont : Continuous w.h :=
  continuous_iff_continuousAt.mpr fun t => (w.diff t).continuousAt

def against (u : ℝ → ℝ) (t : ℝ) :=
  w.h t * (u t:ℂ) - w.h 0 * (u 0:ℂ) - ∫ r in (0:ℝ)..t, w.d r * (u r:ℂ)

theorem against_cont (hc : Continuous u) : Continuous (w.against u) :=
  ((w.cont.mul (Complex.continuous_ofReal.comp hc)).sub continuous_const).sub
    (intervalIntegral.continuous_primitive (fun a b =>
      (w.smooth.mul (Complex.continuous_ofReal.comp hc)).intervalIntegrable a b) 0)

theorem re_eq (x : ℝ) (hu : IntervalIntegrable (fun t => w.d t * (u t:ℂ)) volume 0 x) :
    (w.against u x).re = w.realPart.primitive u x := by
  have hi := Complex.reCLM.intervalIntegral_comp_comm hu
  simp only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] at hi
  simp only [against,realPart,Weight.primitive,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,hi]

theorem im_eq (x : ℝ) (hu : IntervalIntegrable (fun t => w.d t * (u t:ℂ)) volume 0 x) :
    (w.against u x).im = w.imagPart.primitive u x := by
  have hi := Complex.imCLM.intervalIntegral_comp_comm hu
  simp only [Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add] at hi
  simp only [against,imagPart,Weight.primitive,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add,hi]

theorem increment (hc : Continuous u) (x y : ℝ) :
    w.against u y - w.against u x =
      w.h y * (u y:ℂ) - w.h x * (u x:ℂ) - ∫ r in x..y, w.d r * (u r:ℂ) := by
  have h : Continuous (fun t => w.d t * (u t:ℂ)) := w.smooth.mul (Complex.continuous_ofReal.comp hc)
  have he := intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable (μ:=volume) 0 x)
    (h.intervalIntegrable x y)
  unfold against
  rw [←he]; ring

end CWeight

end UV.MovingChargedDepth.Maximal
