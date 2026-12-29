import UV.LocalNormalMoments

/-! Both local costs are measured against the actual squared wavefunction. The Gaussian normal vacuum and the non-vacuum charge density need not be independent. -/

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
variable (B:Region) [IsProbabilityMeasure η]
variable [BorelSpace E]

def dens (v:D) (p:S × Ω):ℝ:=‖L.J p.2 v‖^2
def square (v:D) (p:S × Ω):ℝ:=(L.chi p.1 p.2)^2*L.dens v p
def Q (P:Depth) (v:D) (p:S × Ω):ℝ:=qcost P (L.chi p.1 p.2)*L.dens v p

theorem dens_i (v:D):Integrable (L.dens v) (B.μ.prod η):=by
  simpa only [dens,localPower,rpow_zero,one_mul] using L.power_i B v 0

theorem dens_mass (v:D):(∫ p,L.dens v p ∂B.μ.prod η)=B.V*‖ι v‖^2:=by
  rw [integral_prod _ (L.dens_i B v)]
  simp only [dens,L.isometry,integral_const,B.mass,smul_eq_mul]

theorem square_i (v:D):Integrable (L.square v) (B.μ.prod η):=by
  refine ((L.power_i B v 1).sub (L.dens_i B v)).congr ?_
  filter_upwards with p
  rw [Pi.sub_apply,localPower,rpow_one,square,dens];ring

theorem Q_i (P:Depth) (v:D):Integrable (L.Q P v) (B.μ.prod η):=L.power_i B v (5*P.δ/3)

variable [CompleteSpace W]

theorem sq_bound (v:D):(∫ p,L.square v p ∂B.μ.prod η)≤
    4*(cost F/F.M)*(q v v).re+2*B.V*‖ι v‖^2:=by
  obtain ⟨i,h⟩:=L.counted B v
  have u:=L.square_i B v
  rw [integral_prod _ u]
  refine (integral_mono u.integral_prod_left ((i.const_mul 4).add'' (integrable_const
    (2*‖ι v‖^2))) (L.local_squared v)).trans ?_
  rw [integral_add (i.const_mul _) (integrable_const _),integral_const,
    B.mass,smul_eq_mul,integral_const_mul]
  linarith

end Vacuum
end UV.LocalNormal
