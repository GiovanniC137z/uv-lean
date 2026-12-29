import UV.RelativisticFlightSeaMatrix

/-! Square sums of endpoint rows and Hilbert–Schmidt kernels follow by two finite-measure integrations. The estimates work for an arbitrary outgoing time, including a time beyond the slab. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
namespace Ribbon
variable {M} (A:M.Ribbon n d) (u:M.Trial n) (h:M.ready u)

theorem section_int (k:Site) (x:SpinTime d):
    Integrable (fun y=>‖(A.kernel (u,k)).val x y‖^2) (M.filmLaw d):=by
  let K:=A.kernel (u,k)
  have a:Measurable (K.val x):=K.measurable.comp (measurable_const.prodMk measurable_id)
  exact Integrable.of_bound (a.norm.pow_const 2).aestronglyMeasurable (K.bound^2)
    (.of_forall fun y=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (K.bounded x y) _)

include h
theorem row_bound (x:SpinTime d) (s:Finset Site):
    ∑ k∈s,‖A.out (u,k) x‖^2≤M.tollOf A.fee u h^2*M.spinBill d u.1.1:=by
  simp_rw [out,row_mass]
  rw [←integral_finset_sum _ (fun k _=>A.section_int u k x)]
  have i:Integrable (fun y:SpinTime d=>M.demand u.1.1 y.1) (M.filmLaw d):=
    (M.demand_int _).comp_fst (spinCount d)
  refine (integral_mono_ae (integrable_finset_sum _ fun k _=>A.section_int u k x)
    (i.const_mul (M.tollOf A.fee u h^2)) ?_).trans_eq ?_
  · have a:∀ᵐ y:SpinTime d ∂M.filmLaw d,y.1∈Ioc 0 M.T:=
      (Measure.quasiMeasurePreserving_fst (ν:=spinCount d)).ae (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=M.T)))
    filter_upwards [a] with y e using A.pay u h x y e s
  rw [integral_const_mul,filmLaw,spaceTime,integral_fun_fst (M.demand u.1.1),smul_eq_mul,
    spinBill,B,neutralRadialOccupation,intervalIntegral.integral_of_le M.ht.le,mul_comm ((spinCount d).real univ)]
  rfl

def squares (z:M.Shot n):=squareCost (M.filmLaw d) (A.kernel z)
theorem total_bound (s:Finset Site):
    ∑ k∈s,A.squares (u,k)≤M.tollOf A.fee u h^2*M.volumeBill d u.1.1:=by
  let μ:=M.filmLaw d
  have i (k:Site):=Magnetic.square_int μ (A.kernel (u,k))
  have e (k:Site):A.squares (u,k)=∫ x,∫ y,‖(A.kernel (u,k)).val x y‖^2 ∂μ ∂μ:=
    integral_prod _ (i k)
  simp_rw [e]
  rw [←integral_finset_sum _ (fun k _=>(i k).integral_prod_left)]
  refine (integral_mono (integrable_finset_sum _ fun k _=>(i k).integral_prod_left)
    (integrable_const (M.tollOf A.fee u h^2*M.spinBill d u.1.1)) ?_).trans_eq ?_
  · intro x
    have a:=A.row_bound u h x s
    simp_rw [out,row_mass] at a
    exact a
  rw [integral_const,smul_eq_mul,volumeBill]
  unfold μ;ring

end Ribbon

end Model

end UV.OpticalMoment
