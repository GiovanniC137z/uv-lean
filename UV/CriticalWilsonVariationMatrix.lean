import UV.CriticalWilsonVariationCap

/-! Reconstruct the full real Fréchet derivative from variations in the coordinate basis. The compact-ball majorant has moments of all orders. -/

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

namespace Variation
def proj (i:I):E→L[ℝ] ℝ:=ContinuousLinearMap.proj i
def basis (i:I):E:=Pi.single i 1
def dj (J:E→Sample→ℂ) (x:E) (X:Sample):E→L[ℝ] ℂ:=fderiv ℝ (fun y=>J y X) x

theorem represent (L:E→L[ℝ] ℂ):
    L=∑ i:I,(proj i).smulRight (L (basis i)):=by
  ext x
  have e:x=∑ i:I,x i • basis i:=by
    ext k
    simp [Finset.sum_apply,basis,Pi.single_apply]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    proj,ContinuousLinearMap.proj_apply,←map_smul,←map_sum]
  exact congrArg L e

theorem measurable_dj (h:Variation A J) (x:E):Measurable (dj J x):=by
  have e:dj J x=fun X=>∑ i:I,(proj i).smulRight (vary J (basis i) x X):=
    funext fun X=>represent (dj J x X)
  rw [e]
  apply Finset.measurable_sum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ E ℂ (proj i)).continuous.measurable.comp
    ((h.derivative (basis i)).meas x))

theorem derivative_cap (h:Variation A J) (a:E):
    ∃ U:Sample→ℝ,Moment U ∧ ∀ x∈Metric.ball a 1,∀ X,‖dj J x X‖≤U X:=by
  choose U m b using fun i:I=>(h.derivative (basis i)).cap a
  let f:=fun i:I=>fun X=>‖proj i‖*U i X
  refine ⟨_,Moment.fin (f:=f) Finset.univ (fun i=>(Moment.const (norm_nonneg _)).mul (m i)),?_⟩
  intro x hx X
  rw [represent (dj J x X)]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_left (b i x hx X) (norm_nonneg _)

end Variation


end UV.CriticalWilson
