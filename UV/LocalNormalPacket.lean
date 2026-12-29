import UV.LocalNormalHS
import UV.LocalNormalAbsorb

/-! Measurable full-space hole packet with the hole endpoint compressed to the same region as the particle. The row bound is after normal averaging on the actual test vector. -/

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
namespace Vacuum
variable (L:Vacuum ι q F E W η)
variable (B:Region)
variable (P:Depth) (j:Jet)

def localKernel (p:S × Ω) (y:S):ℝ:=
  j.hop P (fun c=>L.chi c p.2) (p.1,y)

def packet (p:S × Ω):S→ℝ:=B.set.indicator (L.localKernel P j p)
def row (p:S × Ω):ℝ:=∫ y,(L.packet B P j p y)^2

theorem row_eq (p:S × Ω):L.row B P j p=∫ y,L.localKernel P j p y^2 ∂B.μ:=by
  have e (y:S):(L.packet B P j p y)^2=B.set.indicator (fun z=>L.localKernel P j p z^2) y:=by
    by_cases a:y∈B.set <;> simp [packet,a]
  unfold row
  simp_rw [e,integral_indicator B.measurable];rfl

theorem row_nn (p:S × Ω):0≤L.row B P j p:=integral_nonneg (fun _=>sq_nonneg _)

theorem packet_m:Measurable (Function.uncurry (L.packet B P j)):=by
  have e:Function.uncurry (L.packet B P j)=(Prod.snd ⁻¹' B.set).indicator
    (Function.uncurry (L.localKernel P j)):=by
    funext p
    by_cases a:p.2∈B.set <;>simp [Function.uncurry,packet,a]
  rw [e]
  apply Measurable.indicator _ (measurable_snd B.measurable)
  unfold Function.uncurry localKernel Jet.hop
  apply j.measurable_K
  · unfold coordinates;fun_prop
  exact ((show Measurable P.w by unfold Depth.w;fun_prop).comp
    (L.chi_m (by unfold coordinates;fun_prop) (by fun_prop))).pow_const _

theorem row_m:Measurable (L.row B P j):=
  ((L.packet_m B P j).pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable

end Vacuum
end UV.LocalNormal
