import UV.LocalNormalMixture
import UV.LocalNormalScalarTame

/-! Absolute integrability also before integrating either the displacement or the two time parameters. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
open UV.RigidFinish Clock
namespace Scalar
local notation "R" => (ℝ × ℝ)
local notation "Ω" => ((ℝ × ℝ) × S)

def part (m d a:ℝ) (r:Ω) (z:S):ℂ:=
  ((rate m d r.1*mass r.2*poissonDensity a (loc d z r):ℝ):ℂ)

theorem part_i {m a:ℝ} (p:0<m) (h:0<a) (d:ℝ):
    Integrable (Function.uncurry (part m d a)) (law.prod volume):=by
  obtain ⟨W,w,wi,e⟩:=tax_bound p
  have b:Measurable (Function.uncurry (part m d a)):=by
    unfold Function.uncurry part loc rate Clock.shift mass twoBandDisplacementDensity poissonDensity
    fun_prop
  let B:=(a+5)*(4/π^2)*(1+a⁻¹)^4
  refine by_weight b (wi.mul_const B) ?_
  intro r z
  have t:(((1+‖z‖)^4:ℝ):ℂ)*part m d a r z=tax m d z r*(Poisson.lifted (loc d z r) a:ℂ):=by
    rw [tax,part,Poisson.lifted,←Complex.ofReal_mul,←Complex.ofReal_mul]
    congr 1;field_simp
  have u:‖Poisson.lifted (loc d z r) a‖≤B:=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (Poisson.cost _ h le_rfl)
  dsimp only [Function.uncurry]
  rw [←Real.norm_of_nonneg (by positivity:0≤(1+‖z‖)^4),←Complex.norm_real,←norm_mul,
    t,norm_mul,Complex.norm_real]
  exact mul_le_mul (e _ _ _) u (norm_nonneg _) (w r)

end Scalar
end UV.LocalNormal
