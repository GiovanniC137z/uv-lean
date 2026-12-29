import UV.OpticalEndpointArbitraryLifts

/-! A pointwise spatial estimate is needed only for one of the two factors in the square mass. -/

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


theorem three_power {r:ℝ} (hr:r∈Ioc (0:ℝ) 1) :
    (M.pulse r)⁻¹^(3+M.E.b)≤M.E.rate r := by
  apply M.price_power hr
  have h:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) M.E.b) M.E.ha.le
  norm_num [Exponents.detPower]
  linarith

theorem point_cost :
    ∃ D:ℝ,0≤D ∧ ∀ p:M.Path,M.inside p→∀ A:Flux,∀ e t:ℝ,∀ x y:Mesh,
      ‖M.spatialStep p A e t x y‖≤D*(M.pulse (p.val (M.clip t)))⁻¹^(3+M.E.b) := by
  obtain ⟨C,c,h⟩:=M.wideImages
  refine ⟨M.widenPrice*C,mul_nonneg M.widen_nn c,fun p hp A e t x y=>?_⟩
  by_cases w:x.1∈M.cell ∧ y.1∈M.cell
  · have q:=h _ ⟨p.property _ (M.clip_in t),hp _ (M.clip_in t)⟩ _ w.1 _ w.2
    refine (M.spatialStep_le p A e t x y).trans ((mul_le_mul_of_nonneg_left q (M.spreadRate_nn _)).trans_eq ?_)
    rw [spreadRate,pow_add]
    ring
  · rw [spatialStep,if_neg w,norm_zero]
    exact mul_nonneg (mul_nonneg M.widen_nn c)
      (pow_nonneg (inv_nonneg.mpr (M.pulse_pos (p.property _ (M.clip_in t))).le) _)

theorem step_bounded (p:M.Path) (hp:M.inside p) :
    ∃ D:ℝ,0≤D ∧ ∀ A:Flux,∀ e t:ℝ,∀ x y:Mesh, ‖M.spatialStep p A e t x y‖≤D := by
  obtain ⟨C,c,b⟩:=M.point_cost
  obtain ⟨D,d⟩:=isCompact_Icc.bddAbove_image (M.E.rate_c p)
  refine ⟨C*max 0 D,by positivity,fun A e t x y=>(b p hp A e t x y).trans ?_⟩
  have h:=M.three_power (r:=p.val (M.clip t)) ⟨p.property _ (M.clip_in t),hp _ (M.clip_in t)⟩
  exact mul_le_mul_of_nonneg_left (h.trans
    ((d (mem_image_of_mem _ (M.clip_in _))).trans (le_max_right ..))) c

end Model

end UV.OpticalMoment
