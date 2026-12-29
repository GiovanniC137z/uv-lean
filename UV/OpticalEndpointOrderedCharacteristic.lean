import UV.OpticalEndpointOrderedGauge

/-! The shared Maxwell field gives the full quadratic cost on every finite word, including the diagonal and every cross term. -/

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


open SlabOrder UV.SlabPhoton
variable {I:Type} [Countable I] (b:HilbertBasis I ℝ NoiseSpace)

open UV.SlabPhoton.Vacuum (character)
variable {κ:Type} (s:Finset κ) (p:M.Path) (u:κ→Address) (n:κ→LiftIndex) (c:κ→ℝ)
def superpose := ∑ j∈s,c j • M.current p (u j) (n j)

theorem gauge_sum :
    (fun ξ=>∑ j∈s,c j*(M.gauge b (p,ξ)).dose (u j) (n j)) =ᵐ[white I]
      (fieldVar b (M.superpose s p u n c):(I→ℝ)→ℝ) := by
  classical
  unfold superpose
  induction s using Finset.induction_on with
  | empty=>
    simp only [Finset.sum_empty,field_zero]
    exact (Lp.coeFn_zero ..).symm
  | @insert j s h ih=>
    simp only [Finset.sum_insert h,field_linear]
    filter_upwards [M.gauge_ae b p (u j) (n j),ih,
      Lp.coeFn_smul (c j) (fieldVar b (M.current p (u j) (n j))),
      Lp.coeFn_add (c j • fieldVar b (M.current p (u j) (n j)))
        (fieldVar b (M.superpose s p u n c))] with ξ f g d w
    unfold superpose at w
    rw [w,Pi.add_apply,d,Pi.smul_apply,smul_eq_mul,f,g]

theorem superpose_sq : ‖M.superpose s p u n c‖^2 =
    ∑ j∈s,∑ l∈s,c j*c l*inner ℝ (M.current p (u j) (n j)) (M.current p (u l) (n l)) := by
  rw [←real_inner_self_eq_norm_sq,superpose,sum_inner]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]

theorem gauge_character (e:ℝ) :
    (∫ ξ,character (e*(∑ j∈s,c j*(M.gauge b (p,ξ)).dose (u j) (n j))) ∂white I)=
      Complex.exp ((-(e^2*‖M.superpose s p u n c‖^2)/2:ℝ):ℂ) := by
  rw [←field_character b]
  apply integral_congr_ae
  filter_upwards [M.gauge_sum b s p u n c] with ξ w
  rw [w]

end Model

end UV.OpticalMoment
