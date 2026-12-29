import UV.CriticalWilsonShiftSpace
import UV.CriticalWilsonExchange

/-! Finite collections of real pre-readout translations and complex linear Maxwell sources. An amplitude may occur in either family or in both. The scalar subtraction from translating the probe is retained. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical
open UV.HeatLinkProbe
local notation "μ" => commonGaussian 4
local notation "Slot" => ModeSlot 4
open Tame
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)

structure Family (I:Type) where
  H:I→Sample
  P:I→Sample
  c:I→ℂ
  shift:∀ i,Tame (H i)
  probe:∀ i,Tame (P i)

namespace Family
variable (F:Family I)
def move (x:E):=mix F.H x
def amplitude (i:I) (x:E):ℂ:=F.c i*x i
def external (x:E) (X:Sample):=∏ i,Complex.exp (F.amplitude i x*linear (F.P i) X)
def compensate (x:E):=∏ i,Complex.exp (-(F.amplitude i x*pairing (F.P i) (F.move x)))
def change (x:E) (X:Sample):ℂ:=
  (shiftDensity (F.move x) (linear (F.move x)) X:ℂ) * (F.compensate x*F.external x X)

theorem move_ok (x:E):Tame (F.move x):=mix_ok F.shift x

theorem external_meas (x:E):Measurable (F.external x):=
  Finset.measurable_prod _ (fun i _=>Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp (F.probe i).meas).const_mul _))

theorem translated (x:E) {X:Sample} (hx:X∈regularSet):
    F.external x (X-F.move x)=F.compensate x*F.external x X:=by
  rw [external,compensate,external,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [(F.move_ok x).subtract (F.probe i) hx,←Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem density_eq (x:E) (X:Sample):
    (shiftDensity (F.move x) (linear (F.move x)) X:ℂ)=
    Complex.exp (-(shiftNorm (F.move x):ℂ))*
      ∏ i,Complex.exp ((2*(x i:ℂ))*linear (F.H i) X):=by
  rw [shiftDensity,move,mix_read F.shift,Complex.ofReal_exp,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_sum,←Complex.exp_sum,←Complex.exp_add]
  simp only [Complex.ofReal_ofNat,Complex.ofReal_mul,Finset.mul_sum,mul_assoc,sub_eq_add_neg,add_comm]

theorem include_real {f:E→ℝ} (h:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (fun x=>(f x:ℂ)):=
  Complex.ofRealCLM.contDiff.comp h

theorem amp_smooth (i:I):ContDiff ℝ ∞ (F.amplitude i):=by
  exact contDiff_const.mul (include_real (f:=fun x:E=>x i) (by fun_prop))

theorem compensate_smooth:ContDiff ℝ ∞ F.compensate:=by
  unfold compensate
  apply contDiff_prod
  intro i _
  simp_rw [move,Tame.pair_comm (F.P i),mix_pair F.shift _ (F.probe i)]
  have h:ContDiff ℝ ∞ (fun x:E=>∑ j,x j*pairing (F.H j) (F.P i)):=by fun_prop
  exact ((F.amp_smooth i).mul (include_real h)).neg.cexp

theorem norm_smooth:ContDiff ℝ ∞ (fun x=>Complex.exp (-(shiftNorm (F.move x):ℂ))):=by
  have h:ContDiff ℝ ∞ (fun x=>shiftNorm (F.move x)):=by
    simp_rw [move,mix_norm F.shift]
    fun_prop
  exact (include_real h).neg.cexp
end Family


end UV.CriticalWilson
