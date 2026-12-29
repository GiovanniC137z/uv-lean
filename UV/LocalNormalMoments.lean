import UV.LocalNormalVacuum
import UV.LocalNormalSublinear

/-! Spatially integrated normal measurements and all finite inverse-depth powers on the free cylindrical domain. -/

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

def localPower (b:ℝ) (p:S × Ω):ℝ:=(1+L.chi p.1 p.2^2)^b

theorem moment (b:ℝ):Integrable (L.localPower b) (B.μ.prod η) ∧
    (∫ p,L.localPower b p ∂B.μ.prod η)=B.V*∫ t:ℝ,(1+t^2)^b ∂gaussianReal 0 1:=by
  let f:=fun t:ℝ=>(1+t^2)^b
  have h:Measurable f:=by unfold f;fun_prop
  have e (x:S):(∫ o,L.localPower b (x,o) ∂η)=∫ t,f t ∂gaussianReal 0 1:=by
    rw [←(L.law x).map_eq,integral_map (L.law x).measurable.aemeasurable h.aestronglyMeasurable]
    rfl
  have i:Integrable (L.localPower b) (B.μ.prod η):=by
    apply (integrable_prod_iff (h.comp L.read).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x=>(L.law x).integrable_comp_of_integrable (gaussian_polynomial b),?_⟩
    have g (x:S) (o:Ω):‖f (L.chi x o)‖=L.localPower b (x,o):=by
      exact Real.norm_of_nonneg (by unfold f;positivity)
    simp only [Function.comp_apply,Function.uncurry,g,e]
    exact integrable_const _
  refine ⟨i,?_⟩
  rw [integral_prod _ i]
  simp_rw [e]
  rw [integral_const,B.mass,smul_eq_mul]

variable [BorelSpace E]
theorem power_i (v:D) (b:ℝ):
    Integrable (fun p:S × Ω=>L.localPower b p*‖L.J p.2 v‖^2) (B.μ.prod η):=by
  obtain ⟨C,h,e⟩:=L.cylindrical v
  refine ((L.moment B b).1.mul_const (C^2)).mono' ?_ ?_
  · have l:=L.meas v
    have t:=L.chi_m (α:=S × Ω) measurable_fst measurable_snd
    unfold localPower
    fun_prop
  filter_upwards with p
  have g:0≤L.localPower b p:=by unfold localPower;positivity
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (e _) 2) g

end Vacuum
end UV.LocalNormal
