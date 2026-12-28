import UV.OpticalEndpointHopStationary

/-! Change of radial law inside the full joint integral. This factors out precisely the free ground energy exp(−T Eⱼ) at both the numerator and denominator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open Hopping
open ProbabilityTheory RadialCut
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)

attribute [local instance] radial_stationary
theorem preparation_read (t:ℝ) :
    ∀ᵐ p ∂M.law,read a.v (p.val t)=(f.f (p.val t):ℂ) := by
  have d : (Model.read a.v)=ᵐ[M.law.map (fun p=>p.val t)] fun r=>(f.f r:ℂ) := by
    rw [neutral_continuous_radial_marginal M.ht t]
    exact f.relative_read
  exact ae_of_ae_map (observe t).aemeasurable d

theorem external_density :
    ∀ᵐ p ∂M.law,(f.density p:ℂ)=(exp (a.e*M.T):ℂ)*M.external a.v a.v j.val p := by
  filter_upwards [M.preparation_read f 0,M.preparation_read f M.T] with p h u
  rw [external,h,u,Complex.conj_ofReal,Hopping.Profile.density,Hopping.Profile.endWeight,
    Hopping.Profile.incoming,angular]
  have d : M.T*(a.e-energy) + -penalty j p=
      a.e*M.T+ -(energy*M.T+(j.val:ℝ)^2*M.clock p M.T) := by
    change _ + -((j.val:ℝ)^2*M.clock p M.T)=_
    ring
  rw [←mul_assoc,←exp_add,d,exp_add]
  push_cast
  ring

def attached (N:ℕ) {X:Type} [MeasurableSpace X] (φ:M.Phase X) (q:M.Path × X) :=
  M.relative N q.1 (φ.value q)

theorem attached_m (N:ℕ) {X:Type} [MeasurableSpace X] (φ:M.Phase X) :
    Measurable (M.attached N φ) :=
  M.relative_m N (p:=Prod.fst) (φ:=φ.value) measurable_fst φ.m φ.c φ.unit

theorem prepared_bound (q:M.Unscaled) (N:ℕ) (φ:M.Phase q.aux) :
    Integrable (M.integrand (M.attached N φ) q.F)
      ((f.charged M.ht).prod (q.fractions.prod (carriers q.n q.ν))) := by
  obtain ⟨_,_,h⟩:=M.uniform_graph q N
  rw [Hopping.Profile.charged,prod_withDensity_left (f.density_m M.ht).ennreal_ofReal,
    integrable_withDensity_iff_integrable_smul'
      (show Measurable (fun z:M.Input q.aux q.carrier q.n=>ENNReal.ofReal (f.density z.1))
        from (f.density_m M.ht).ennreal_ofReal.comp measurable_fst)
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply ((h φ j a.v a.v).1.const_mul (exp (a.e*M.T):ℂ)).congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (M.external_density f)] with z e
  rw [ENNReal.toReal_ofReal (f.density_nn M.ht _),Complex.real_smul,e]
  unfold sectorGraph integrand attached weight
  ring

end Model

end UV.OpticalMoment
