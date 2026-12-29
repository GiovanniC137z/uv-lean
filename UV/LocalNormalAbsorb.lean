import UV.LocalNormalDensity

/-! Infinitesimal form estimate at exactly δ < 3/5, uniform in the spatial region. It follows from the CCR and packet Bessel bound without requiring an independent site approximation or a logarithmic Sobolev premise. -/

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
variable [IsProbabilityMeasure η]
variable [BorelSpace E]

variable [CompleteSpace W] (P:Depth)

theorem absorb (d:P.δ<3/5) {K ε:ℝ} (a:0≤K) (p:0<ε):
    ∃ A:ℝ,0≤A ∧ ∀ (B:Region) (v:D),
      K*(∫ z,L.Q P v z ∂B.μ.prod η)≤ε*(q v v).re+A*B.V*‖ι v‖^2:=by
  let b:=4*(cost F/F.M)
  have y:0≤b:=by unfold b;have :=cost_pos F;have :=F.positive;positivity
  let r:=ε/(1+K*b)
  have m:0<r:=by unfold r;positivity
  have l:K*r*b≤ε:=by
    have e:r*(1+K*b)=ε:=div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨C,i,h⟩:=sublinear P d m
  refine ⟨K*(2*r+C),by positivity,fun B v=>?_⟩
  have t:=L.square_i B v
  have u:=L.dens_i B v
  have w (z:S × Ω):L.Q P v z≤r*L.square v z+C*L.dens v z:=by
    rw [Q,square,←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)
  have g:=integral_mono (L.Q_i B P v) ((t.const_mul r).add'' (u.const_mul C)) w
  rw [integral_add (t.const_mul _) (u.const_mul _),integral_const_mul,integral_const_mul,
    L.dens_mass] at g
  have f:=g.trans (add_le_add (mul_le_mul_of_nonneg_left (L.sq_bound B v) m.le) le_rfl)
  refine (mul_le_mul_of_nonneg_left f a).trans ?_
  change K*(r*(b*(q v v).re+_)+_)≤_
  linarith only [mul_le_mul_of_nonneg_right l (L.free.nn v)]

end Vacuum
end UV.LocalNormal
