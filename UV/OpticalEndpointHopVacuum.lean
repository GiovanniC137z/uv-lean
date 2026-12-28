import UV.OpticalEndpointHopJoint

/-! A finite positive onsite-relative vacuum under the prepared stationary ground law. No division is performed on an individual path. -/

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
open UV.FixedShell (Term Coeff)
open UV.FixedShell.Coeff
open ProbabilityTheory RadialCut
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)
variable (small:2*|M.g|<M.m)

def bareVacuum : Term where
  base:=M.Path
  μ:=f.charged M.ht
  val p:=M.relative 1 p (fun _=>1)

theorem charged_wall : ∀ᵐ p ∂f.charged M.ht,M.inside p :=
  (withDensity_absolutelyContinuous ..).ae_le M.good

theorem bare_vacuum_good : (M.bareVacuum f).good := by
  obtain ⟨_,_,_,b⟩:=M.sector_vac_bound 1
  have i:=(b j a.v a.v).1
  change Integrable (fun p=>M.relative 1 p (fun _=>1)) (f.charged M.ht)
  rw [Hopping.Profile.charged,integrable_withDensity_iff_integrable_smul'
    (f.density_m M.ht).ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply (i.const_mul (exp (a.e*M.T):ℂ)).congr
  filter_upwards [M.external_density f] with p h
  rw [ENNReal.toReal_ofReal (f.density_nn M.ht _),Complex.real_smul,h]
  unfold sectorVac weight constantPhase
  dsimp only
  ring

theorem bare_vacuum_positive :
    1≤(M.bareVacuum f).value.re ∧ (M.bareVacuum f).value.im=0 := by
  have i:Integrable (fun p=>M.relative 1 p (fun _=>1)) (f.charged M.ht):=
    M.bare_vacuum_good f
  change 1≤RCLike.re (∫ p,M.relative 1 p (fun _=>1) ∂f.charged M.ht) ∧
    RCLike.im (∫ p,M.relative 1 p (fun _=>1) ∂f.charged M.ht)=0
  rw [←integral_re i,←integral_im i]
  constructor
  · have b:(∫ _:M.Path,(1:ℝ) ∂f.charged M.ht)=1:=by simp
    refine b.ge.trans (integral_mono_ae (integrable_const _) i.re ?_)
    filter_upwards [M.charged_wall f] with p hp
    simp only [relative,if_pos hp]
    exact (M.determinant_real 1 p hp).2
  · refine Eq.trans ?_ (integral_zero M.Path ℝ (μ:=f.charged M.ht))
    apply integral_congr_ae
    filter_upwards [M.charged_wall f] with p hp
    simp only [relative,if_pos hp]
    exact (M.determinant_real 1 p hp).1

end Model

end UV.OpticalMoment
