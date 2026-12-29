import UV.RelativisticFlightGraph
import UV.RelativisticFlightAllLp
import UV.OpticalEndpointInfiniteMinimum

/-! Extract half the true minimum optical height for the sharp single-frequency estimate, independently of the coarser dyadic envelope used to sum all frequencies. -/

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

def minimumAt (P:M.Path) (r:ℝ) (s u:ℝ) (z:Photon) (x:Visit):=
  (exp (r/2*‖M.momentum z.1‖):ℂ)*M.gateAt P s u z x.1

variable (P:M.Path) (r:ℝ) (s u:ℝ) (z:Photon)
theorem minimumAt_m:Measurable (M.minimumAt P r s u z):=
  ((M.gateAt_m (p:=fun _ : Visit=>P) measurable_const measurable_fst
    (z:=fun _=>z) measurable_const (s:=fun _=>s) measurable_const (u:=fun _=>u)
    measurable_const)).const_mul _

theorem minimumAt_bound (hp:M.lowerLength P r) (hs:0≤s) (hu:u≤M.T) (x:Visit):
    ‖M.minimumAt P r s u z x‖≤1 ∧
    ‖M.minimumAt P r s u z x‖^2≤exp (-(M.aperture P x.1*‖M.momentum z.1‖)):=by
  by_cases h:x.1∈Ioc s u
  · have l:=show 2*(r/2)≤M.aperture P x.1 from by
      rw [show 2*(r/2)=r by ring]
      exact hp.2.1 _ (show x.1∈Icc 0 M.T from ⟨hs.trans h.1.le,h.2.trans hu⟩)
    have r:=mul_le_mul_of_nonneg_right l (norm_nonneg (M.momentum z.1))
    have k:=mul_nonneg (half_pos hp.1).le (norm_nonneg (M.momentum z.1))
    rw [minimumAt,gateAt,indicator_of_mem h,norm_mul,M.flightSample_norm,Complex.norm_real,
      Real.norm_of_nonneg (exp_nonneg _),←exp_add,exp_le_one_iff,←exp_nat_mul,exp_le_exp]
    push_cast;constructor <;> linarith
  simp [minimumAt,gateAt,h,exp_nonneg]

theorem minimum_pay (P:M.Path) (r:ℝ) (hp:M.lowerLength P r) {s u:ℝ} (hs:0≤s) (hu:u≤M.T) (z:Photon):
    constant M.d*(L (M.momentum z.1)*(∫ x,‖M.minimumAt P r s u z x‖^2 ∂M.slab.prod visits))≤
      M.spanCost P:=by
  have h:=M.minimumAt_bound P r s u z hp hs hu
  have a:=visit_i M.T (M.minimumAt_m P r s u z) (fun x=>(h x).1)
  apply mul_le_mul_of_nonneg_left _ (constant_nn _)
  rw [←integral_const_mul]
  refine le_trans (b:=∫ x,(1+M.a⁻¹)*M.demand P x.1 ∂M.slab.prod visits)
    (integral_mono_ae (a.const_mul _) (((M.demand_int P).comp_fst visits).const_mul _) ?_) ?_
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=M.slab) (ν:=visits)).ae (ae_restrict_mem measurableSet_Ioc)] with x hx
    exact (mul_le_mul_of_nonneg_left (h x).2 (L_pos _).le).trans
      (M.damp_spend _ (P.property _ (Ioc_subset_Icc_self hx)))
  rw [integral_const_mul,integral_fun_fst (M.demand P),show visits.real univ=1 by simp,
    one_smul,B,neutralRadialOccupation,intervalIntegral.integral_of_le M.ht.le]
  exact le_rfl

end Model

end UV.OpticalMoment
