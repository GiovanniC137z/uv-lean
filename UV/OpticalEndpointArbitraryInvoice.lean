import UV.OpticalEndpointArbitraryPhysical
import UV.OpticalEndpointArbitraryCost

/-! Two heat factors cost exactly the integrated radial demand. One row is unfolded with unit mass and only the other uses its pointwise bound. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator


theorem row_invoice :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→∀ A:Flux,∀ e:ℝ,∀ t∈Ioc 0 M.T,∀ x:Mesh,
      (∫ y,‖(M.movingBackground p A e).hop t x y‖^2 ∂M.meshLaw)≤C*M.demand p t := by
  obtain ⟨D,d,b⟩:=M.point_cost
  let d₀:=(Measure.count (α:=Slot)).real univ
  have h:0≤d₀:=measureReal_nonneg
  have w:=M.widen_nn
  refine ⟨D*M.widenPrice*d₀,by positivity,fun p hp A e t ht x=>?_⟩
  have t0:=M.clip_self (Ioc_subset_Icc_self ht)
  have r:p.val t∈Ioc (0:ℝ) 1:=⟨p.property _ (Ioc_subset_Icc_self ht),hp _ (Ioc_subset_Icc_self ht)⟩
  let Z:=D*(M.pulse (p.val t))⁻¹^(3+M.E.b)
  let F:=M.images (2*M.lapseAt p t) x.1
  have u:=M.image_i (mul_pos (by norm_num: (0:ℝ)<2) (M.lapseAt_pos p t)) x.1
  calc
    _≤ ∫ y:Mesh,Z*(M.spreadRate (p.val t)*F y.1) ∂M.meshLaw:=by
      apply integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
        (((u.comp_fst (Measure.count (α:=Slot))).const_mul _).const_mul _)
      refine ae_of_all _ fun y=>?_
      have k:=b p hp A e t x y
      have l:=M.spatialStep_le p A e t x y
      rw [t0] at k l
      simp only [movingBackground,if_pos hp,pow_two]
      exact mul_le_mul k l (norm_nonneg _) ((norm_nonneg _).trans k)
    _=D*M.widenPrice*d₀*(M.pulse (p.val t))⁻¹^(3+2*M.E.b):=by
      rw [integral_const_mul,integral_const_mul,integral_fun_fst F,
        show (∫ y,F y ∂M.cellLaw)=1 from M.image_mass
          (mul_pos (by norm_num: (0:ℝ)<2) (M.lapseAt_pos p t)) _,smul_eq_mul,mul_one,
        show 3+2*M.E.b=3+M.E.b+M.E.b by omega,pow_add _ (3+M.E.b)]
      unfold Z spreadRate d₀
      ring
    _≤_:=mul_le_mul_of_nonneg_left (M.spread_invoice r) (by positivity)

end Model

end UV.OpticalMoment
