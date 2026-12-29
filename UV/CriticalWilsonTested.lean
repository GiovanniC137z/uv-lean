import UV.CriticalWilsonVariationMatrix
import UV.CriticalWilsonFubini

/-! Exchange of arbitrary finite real source derivatives and the full coupled integral. The bound is on the operator norm of the derivative for a neighborhood of the point of variation. -/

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
open Chords Variation
local notation "Z" => (DepthPoint × Sample)

structure Tested (T:Z→ℂ):Prop where
  meas:Measurable T
  test:∀ {W:Sample→ℂ},Insert W→Integrable (fun z:Z=>T z*W z.2) totalLaw

def evaluate (T:Z→ℂ) (J:E→Sample→ℂ) (x:E):=∫ z:Z,T z*J x z.2 ∂totalLaw

namespace Tested
variable {T:(DepthPoint × Sample)→ℂ} (g:Tested T) (h:Variation A J)

include g h
theorem evaluate_diff (a:E):
    HasFDerivAt (evaluate T J) (∫ z:Z,T z • dj J a z.2 ∂totalLaw) a ∧
    Integrable (fun z:Z=>T z • dj J a z.2) totalLaw:=by
  obtain ⟨U,m,b⟩:=h.derivative_cap a
  let R (z:Z):=‖T z*(U z.2:ℂ)‖
  have ir:Integrable R totalLaw:=(g.test m.insert).norm
  have d:AEStronglyMeasurable (fun z:Z=>T z • dj J a z.2) totalLaw:=
    (g.meas.smul ((h.measurable_dj a).comp measurable_snd)).aestronglyMeasurable
  have l (z:Z) (x:E) (p:x∈Metric.ball a 1):‖T z • dj J x z.2‖≤R z:=by
    dsimp only [R]
    rw [norm_mul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (m.nn _)]
    exact mul_le_mul_of_nonneg_left (b x p z.2) (norm_nonneg _)
  refine ⟨?_,ir.mono' d (.of_forall (fun z=>l z a (Metric.mem_ball_self zero_lt_one)))⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun x z=>T z*J x z.2) (F':=fun x z=>T z • dj J x z.2) (bound:=R)
    zero_lt_one (.of_forall fun x=>(g.test (h.insert x)).aestronglyMeasurable)
    (g.test (h.insert a)) d (.of_forall l) ir
  exact .of_forall (fun z x _=>(h.diff z.2 x).hasFDerivAt.const_mul (T z))

theorem evaluate_vary (a u:E): fderiv ℝ (evaluate T J) a u=evaluate T (vary J u) a:=by
  obtain ⟨p,q⟩:=g.evaluate_diff h a
  rw [p.fderiv,ContinuousLinearMap.integral_apply q]
  rfl

theorem evaluate_smooth:ContDiff ℝ ∞ (evaluate T J):=by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing J with
  | zero=>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x=>(g.evaluate_diff h x).1.continuousAt
  | succ n ih=>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x=>(g.evaluate_diff h x).1.differentiableAt,by simp,fun u=>?_⟩
    simp_rw [g.evaluate_vary h]
    exact ih (h.derivative u)

end Tested


end UV.CriticalWilson
