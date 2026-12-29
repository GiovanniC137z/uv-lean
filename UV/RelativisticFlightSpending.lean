import UV.RelativisticFlightReadout

/-! Compensated jump spending after extraction of the spatial covariance envelope. The remaining cost is an additive occupation, even during an excursion arbitrarily close to the tip. -/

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

def spanCost (P:M.Path):=constant M.d*((1+M.a⁻¹)*M.B P)
def spanMax (P:M.Path):=H M.d+M.spanCost P

theorem spanAfford:M.Affordable M.spanCost:=by
  have a:=M.ha
  exact (M.fixed_afford (constant_nn M.d)).mul
    ((M.fixed_afford (show 0≤1+M.a⁻¹ by positivity)).mul M.B_afford)
theorem maxAfford:M.Affordable M.spanMax:=
  (M.fixed_afford (zero_le_one.trans (H_one M.hd))).add M.spanAfford
theorem span_bound (P:M.Path):H M.d≤M.spanMax P ∧ M.spanCost P≤M.spanMax P^2:=by
  have a:H M.d≤M.spanMax P:=le_add_of_nonneg_right (M.spanAfford.2.1 P)
  have b:1≤M.spanMax P:=(H_one M.hd).trans a
  exact ⟨a,(show M.spanCost P≤M.spanMax P from
    le_add_of_nonneg_left (zero_le_one.trans (H_one M.hd))).trans (by nlinarith)⟩

theorem damp_spend (p:S) {r:ℝ} (hr:0<r):
    L p*exp (-(M.width r*‖p‖))≤(1+M.a⁻¹)*M.E.rate r:=by
  have a:=M.width_pos hr
  have b:exp (-(M.width r*‖p‖))≤1:=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg a.le (norm_nonneg p)))
  have c:‖p‖*exp (-(M.width r*‖p‖))≤(M.width r)⁻¹:=by
    rw [← one_div,le_div_iff₀ a,mul_comm _ (M.width r),←mul_assoc]
    exact damp_one _
  rw [L,add_mul,one_mul,add_mul,one_mul]
  exact add_le_add (b.trans (M.cost_one hr)) (c.trans (M.inverse_width hr))

theorem span_pay (P:M.Path) (hp:M.inside P) {s u:ℝ} (hs:0≤s) (hu:u≤M.T) (z:Photon):
    constant M.d*(L (M.momentum z.1)*(∫ x,‖M.scaledAt P s u z x‖^2 ∂M.slab.prod visits))≤
      M.spanCost P:=by
  have h:=M.scaledAt_bound P s u z hp hs hu
  have a:=visit_i M.T (M.scaledAt_m P s u z) (fun x=>(h x).1)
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
