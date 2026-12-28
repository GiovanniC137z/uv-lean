import UV.OpticalEndpointHopReadout

/-! Strong convergence of the actual singular heat product on the specified ground, and its finite-time identity against arbitrary bounded nonnegative terminal tests. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
open RadialCut
attribute [local instance] RadialCut.lawProb
variable {T:ℝ} (ht:0<T) {j:Gap.Sector} {a:Free j}
namespace Profile
variable (f:Profile a)

include ht a in
theorem propagated :
    Tendsto (fun n=>(stepOperator j T n^(2^n:ℕ)) a.v) atTop (𝓝 (exp (-T*a.e) • a.v)) := by
  obtain ⟨y,e,k⟩:=charged_forcing a
  have d : Tendsto (fun n:ℕ=>((2^n:ℕ):ℝ)*tick T n) atTop (𝓝 T) :=
    tendsto_const_nhds.congr (fun n=>by unfold tick;push_cast;field_simp)
  have c : 0≤a.e := (by positivity : 0≤2+(j.val:ℝ)^2).trans a.eigen.energy_floor.le
  have t:=selection_product_limit _ (centrifugal_m j) (centrifugal_nn j)
    _ (tick_pos ht) (tick_zero T) _ d y c k
  rw [←e]
  exact t

def incoming (p:RadialHistory T) := exp (-penalty j p)*f.f (p.val 0)

include ht in
theorem incoming_m : Measurable (@incoming T j a f) := by
  have d : Measurable (penalty (T:=T) j) :=
    measurable_of_tendsto_metrizable (fun n=>amount_m j n) (tendsto_pi_nhds.mpr
      (fun p=>amount_limit ht j p))
  exact d.neg.exp.mul (f.m.comp (observe _))

include ht in
theorem incoming_cap (p:RadialHistory T) : f.incoming p∈Icc 0 f.C := by
  have u := (f.cap (p.val 0)).1
  have e : 0≤penalty j p := ge_of_tendsto (amount_limit ht j p)
    (Eventually.of_forall (fun n=>amount_nn ht j n p))
  exact ⟨mul_nonneg (exp_nonneg _) u,(mul_le_of_le_one_left u
    (exp_le_one_iff.mpr (neg_nonpos.mpr e))).trans (f.cap _).2⟩

theorem free_transition {H:ℝ→ℝ} (m:Measurable H) {D:ℝ} (b:∀ r,H r∈Icc 0 D) :
    (∫ p,H (p.val T)*f.incoming p ∂neutralContinuousRadialLaw ht)=
      exp (T*(energy-a.e))*(∫ r,H r*f.f r ∂law) := by
  letI:=neutral_continuous_radial_probability ht
  have lim : Tendsto (fun n=>∫ p,f.blockTest H n p ∂neutralContinuousRadialLaw ht)
      atTop (𝓝 (∫ p,H (p.val T)*f.incoming p ∂neutralContinuousRadialLaw ht)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>D*f.C)
    · exact fun n=>(f.block_m m n).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun p=>by
        rw [Real.norm_of_nonneg (f.block_bound ht b n p).1];exact (f.block_bound ht b n p).2
    refine ae_of_all _ fun p=>?_
    have e:=((Real.continuous_exp.continuousAt.tendsto.comp (amount_limit ht j p).neg).const_mul (H (p.val T))).mul_const (f.f (p.val 0))
    rw [mul_assoc] at e
    exact e
  obtain ⟨v,hv,e⟩:=f.pairing_test m b
  have l := (Complex.continuous_ofReal.continuousAt.tendsto.comp lim).congr
    (fun n=>f.block_heat ht m b v hv n)
  have z:=((innerSL ℂ v).continuous.continuousAt.tendsto.comp (propagated ht (a:=a))).const_mul
    (exp (T*energy):ℂ)
  apply Complex.ofReal_injective
  refine (tendsto_nhds_unique l z).trans ?_
  change (exp (T*energy):ℂ)*⟪v,exp (-T*a.e) • a.v⟫=_
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,e]
  change (exp (T*energy):ℂ)*((exp (-T*a.e):ℂ)*_)=_
  rw [←mul_assoc,←Complex.ofReal_mul,←exp_add,←Complex.ofReal_mul]
  ring_nf

end Profile

end Hopping

end UV.OpticalMoment
