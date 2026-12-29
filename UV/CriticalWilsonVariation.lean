import UV.CriticalWilsonMoment
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Finite real source parameters, with complex amplitudes on linear Gaussian probes. Each exponential starts at one. The predicate A records the allowed undamped linear observables. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
local notation "μ" => commonGaussian 4
variable {I:Type} [Fintype I]
local notation "E" => (I→ℝ)
variable {A:(Sample→ℝ)→Prop} {J K:(I→ℝ)→Sample→ℂ}

inductive Variation (A:(Sample→ℝ)→Prop) : (E→Sample→ℂ)→Prop
  | scalar (p:E→ℂ) (smooth:ContDiff ℝ ∞ p):Variation A (fun x _=>p x)
  | read (Z:Sample→ℝ) (s:Signal Z) (h:A Z):Variation A (fun _ X=>(Z X:ℂ))
  | tilt (p:E→ℂ) (smooth:ContDiff ℝ ∞ p) (zero:p 0=0)
      (Z:Sample→ℝ) (s:Signal Z) (h:A Z):Variation A (fun x X=>Complex.exp (p x*Z X))
  | add {J K:E→Sample→ℂ}:Variation A J→Variation A K→Variation A (fun x X=>J x X+K x X)
  | mul {J K:E→Sample→ℂ}:Variation A J→Variation A K→Variation A (fun x X=>J x X*K x X)

def vary (J:E→Sample→ℂ) (u x:E) (X:Sample):=fderiv ℝ (fun y=>J y X) x u

namespace Variation

theorem prod {F:Type} (s:Finset F) {f:F→E→Sample→ℂ} (h:∀ i,Variation A (f i)):
    Variation A (fun x X=>∏ i∈s,f i x X):=by
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.prod_empty];exact scalar _ contDiff_const
  | insert i s hi ih=>simp only [Finset.prod_insert hi];exact (h i).mul ih

theorem smooth (h:Variation A J) (X:Sample):ContDiff ℝ ∞ (fun x=>J x X):=by
  induction h with
  | scalar p s=>exact s
  | read _ _ _=>exact contDiff_const
  | tilt p s _ _ _ _=>exact (s.mul contDiff_const).cexp
  | add _ _ a b=>exact a.add b
  | mul _ _ a b=>exact a.mul b

theorem meas (h:Variation A J) (x:E):Measurable (J x):=by
  induction h with
  | scalar _ _=>exact measurable_const
  | read _ s _=>exact Complex.continuous_ofReal.measurable.comp s.meas
  | tilt _ _ _ _ s _=>
    exact Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp s.meas).const_mul _)
  | add _ _ a b=>exact a.add b
  | mul _ _ a b=>exact a.mul b

theorem diff (h:Variation A J) (X:Sample) (x:E):
    DifferentiableAt ℝ (fun y=>J y X) x:=(h.smooth X).differentiable (by simp) x

theorem scalar_jet {p:E→ℂ} (s:ContDiff ℝ ∞ p) (u:E):ContDiff ℝ ∞ (fun x=>fderiv ℝ p x u):=
  (s.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem derivative (h:Variation A J) (u:E):Variation A (vary J u):=by
  induction h with
  | scalar p s=>exact scalar _ (scalar_jet s u)
  | read Z s h=>
    unfold vary
    simp only [fderiv_const_apply,ContinuousLinearMap.zero_apply]
    exact scalar _ contDiff_const
  | tilt p s z Z a b=>
    have d (x:E) (X:Sample):vary (fun y X=>Complex.exp (p y*Z X)) u x X=
        Complex.exp (p x*Z X)*((Z X:ℂ)*fderiv ℝ p x u):=by
      rw [vary,(((s.differentiable (by simp) x).hasFDerivAt.mul_const (Z X:ℂ)).cexp).fderiv]
      rfl
    simp_rw [funext (fun x=>funext (d x))]
    exact (tilt p s z Z a b).mul ((read Z a b).mul (scalar _ (scalar_jet s u)))
  | @add J K j k a b=>
    have d:vary (fun x X=>J x X+K x X) u=fun x X=>vary J u x X+vary K u x X:=by
      funext x X
      exact congrArg (fun g:E→L[ℝ] ℂ=>g u) (fderiv_add (j.diff X x) (k.diff X x))
    rw [d]
    exact a.add b
  | @mul J K j k a b=>
    have d:vary (fun x X=>J x X*K x X) u=fun x X=>J x X*vary K u x X+K x X*vary J u x X:=by
      funext x X
      exact congrArg (fun g:E→L[ℝ] ℂ=>g u) (fderiv_mul (j.diff X x) (k.diff X x))
    rw [d]
    exact (j.mul b).add (k.mul a)

end Variation


end UV.CriticalWilson
