import UV.OpticalEndpointBundleReturn

/-! Square summability of the boundary conversion in any spatial Hilbert basis. The adjoint of the dressed injection acts on the exact terminal row before Bessel's inequality. -/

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


open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
variable (K L R:Entry X)

variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))

variable {J:Type} (d:HilbertBasis J ℂ (Lp ℂ 2 μ))

theorem relay_square : Summable (fun j=>‖M.relay μ K b (d j)‖^2) := by
  let H:=M.spaceTime μ
  let T:=(M.retTerms μ K b).res.comp (M.inlet μ)
  let F:=M.fullEdge K false
  let y (x:X):=SlabKernel.row H F (M.T,x)
  let u j:=M.relay μ K b (d j)
  have a (j:J):∀ᵐ x ∂μ,u j x=⟪T.adjoint (y x),d j⟫:=by
    filter_upwards [M.depart_rep μ K (T (d j))] with x h
    rw [ContinuousLinearMap.adjoint_inner_left,show y x=SlabKernel.row H F (M.T,x) from rfl,row_pair]
    exact h
  let c:=memLp_const (μ:=M.spaceTime μ) (p:=2) (1:ℂ)
  let o:=c.toLp _
  have row_cap (x:X): ‖y x‖≤F.bound*‖o‖:=by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [row_coe H F (M.T,x),c.coeFn_toLp] with z hz e
    rw [show y x z=conj (F.val (M.T,x) z) from hz,show o z=1 from e,Complex.norm_conj,
      norm_one,mul_one]
    exact F.bounded _ _
  apply summable_of_sum_le (c:=∫ _x:X,(‖T.adjoint‖*(F.bound*‖o‖))^2 ∂μ)
    (fun _=>sq_nonneg _)
  intro s
  change ∑ j∈s,‖u j‖^2≤_
  simp_rw [Magnetic.norm_mass]
  rw [←integral_finset_sum _ fun j _=>(Lp.memLp (u j)).integrable_norm_pow (p:=2) (by norm_num)]
  apply integral_mono_ae (integrable_finset_sum _ fun j _=>
    (Lp.memLp (u j)).integrable_norm_pow (p:=2) (by norm_num)) (integrable_const _)
  have e:∀ᵐ x ∂μ,∀ j∈s,u j x=⟪T.adjoint (y x),d j⟫:=(eventually_all_finset s).mpr fun j _=>a j
  filter_upwards [e] with x hx
  have w (j:J) (h:j∈s) : ‖u j x‖^2=‖⟪d j,T.adjoint (y x)⟫‖^2:=by rw [hx j h,norm_inner_symm]
  rw [Finset.sum_congr rfl w]
  refine (d.orthonormal.sum_inner_products_le (s:=s) (T.adjoint (y x))).trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _) ((T.adjoint.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (row_cap x) (norm_nonneg _))) _

end Model

end UV.OpticalMoment
