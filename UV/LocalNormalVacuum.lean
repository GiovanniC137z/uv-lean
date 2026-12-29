import UV.LocalNormalNumber
import UV.LocalNormalPressure
import UV.MagneticConversionGaussian

/-! Free representation data only. The bounded cylindrical test space can use the span of Gaussian plane waves tensored with finite smooth matter packets. The slot identities are the canonical field expansion, CCR and number counting on this free space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.WilsonForm ProbabilityTheory
variable {D X E W Ω:Type} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [MeasurableSpace Ω] {η:Measure Ω}
  {F:NormalField} {ι:D→ₗ[ℂ] X} {q:D→D→ℂ}

structure Vacuum (ι:D→ₗ[ℂ] X) (q:D→D→ℂ) (F:NormalField)
    (E W:Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (η:Measure Ω) where
  free:Principal ι q
  vac:D
  unit:‖ι vac‖=1
  ground:(q vac vac).re=0
  J:Ω→D→ₗ[ℂ] E
  meas:∀ v,Measurable (fun o=>J o v)
  cylindrical:∀ v,∃ C:ℝ,0≤C ∧ ∀ o,‖J o v‖≤C
  isometry:∀ v,(∫ o,‖J o v‖^2 ∂η)=‖ι v‖^2
  constant:∀ o,‖J o vac‖=1
  chi:S→Ω→ℝ
  read:Measurable (Function.uncurry chi)
  law:∀ x,MeasurePreserving (chi x) η (gaussianReal 0 1)
  frame:Frame F W
  remove:D→S→X
  create:D→S→X
  field:∀ v x,(∫ o,(chi x o)^2*‖J o v‖^2 ∂η)=‖remove v x+create v x‖^2
  ccr:∀ v x,‖create v x‖^2=‖remove v x‖^2+‖ι v‖^2
  slots:D→ℕ→W
  parseval:∀ v x,HasSum (fun i=>‖⟪frame.ξ x,slots v i⟫‖^2) (‖remove v x‖^2)
  number:∀ v,∃ N,HasSum (fun i=>‖slots v i‖^2) N ∧ F.M*N≤(q v v).re

namespace Vacuum
variable (L:Vacuum ι q F E W η)

theorem chi_m {α:Type} [MeasurableSpace α] {x:α→S} {y:α→Ω}
    (p:Measurable x) (e:Measurable y):Measurable (fun z=>L.chi (x z) (y z)):=
  L.read.comp (p.prodMk e)

theorem local_squared (v:D) (x:S):(∫ o,(L.chi x o)^2*‖L.J o v‖^2 ∂η)≤
    4*‖L.remove v x‖^2+2*‖ι v‖^2:=by
  rw [L.field]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
  nlinarith only [L.ccr v x,sq_nonneg (‖L.remove v x‖-‖L.create v x‖)]

variable [CompleteSpace W]
theorem counted (B:Region) (v:D):Integrable (fun x=>‖L.remove v x‖^2) B.μ ∧
    (∫ x,‖L.remove v x‖^2 ∂B.μ)≤cost F/F.M*(q v v).re:=by
  obtain ⟨N,h,b⟩:=L.number v
  obtain ⟨i,e⟩:=L.frame.trace_estimate B (L.slots v) h (L.parseval v)
  refine ⟨i,e.trans ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ F.positive]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left b (cost_pos F))
end Vacuum


end UV.LocalNormal
