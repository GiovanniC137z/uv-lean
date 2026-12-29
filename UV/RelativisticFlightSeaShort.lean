import UV.RelativisticFlightSeaPrepare

/-! The occupied determinant approaches the identity along the dyadic prefixes. A single Hardy bound dominates every term after testing at the two endpoints. -/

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
variable (D:PairSpecies d)

theorem sea_same_prefix (n:ℕ) : (M.shorter n).seaRate D=M.seaRate D := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact ((M.shorter n).sea_same D).trans ih

theorem sea_prefix_cap (q:M.History) (n:ℕ) :
    (M.shorter n).T*((M.shorter n).seaRate D*(M.shorter n).B (M.prefixAt q n).1)≤
      (M.shorter n).T*(M.seaRate D*M.B q.1) := by
  rw [M.sea_same_prefix]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (M.strip_bill q n) (M.sea_nn D))
    (M.shorter n).ht.le

theorem sea_prefix_bound (q:M.History) (h:M.inside q.1) (n:ℕ) :
    ‖(M.shorter n).seaVac D (M.prefixAt q n)‖≤exp (M.T*M.seaRate D*M.B q.1) := by
  apply ((M.shorter n).sea_bound D _ (M.prefix_inside q h n)).trans
  rw [exp_le_exp,mul_assoc]
  exact (M.sea_prefix_cap D q n).trans (mul_le_mul_of_nonneg_right (M.shorter_le n)
    (mul_nonneg (M.sea_nn D) (M.B_nonneg _)))

theorem sea_prefix_limit (q:M.History) (h:M.inside q.1) :
    Tendsto (fun n=>(M.shorter n).seaVac D (M.prefixAt q n)) atTop (𝓝 1) := by
  have b:=(Real.continuous_exp.continuousAt.tendsto.comp
    (M.to_origin.mul_const (M.seaRate D*M.B q.1))).sub_const 1
  rw [zero_mul,exp_zero,sub_self] at b
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
    (fun _=>norm_nonneg _) fun n=>?_
  exact ((M.shorter n).sea_defect D _ (M.prefix_inside q h n)).trans
    (sub_le_sub (exp_le_exp.mpr (M.sea_prefix_cap D q n)) le_rfl)


variable (v:State) (f:Test)
def shortFlight (n : ℕ) (q : M.History) :=
  (M.shorter n).seaForm D v (injectTest f) (M.prefixAt q n)
theorem shortFlight_m (n : ℕ) : Measurable (M.shortFlight D v f n) :=
  ((M.shorter n).seaForm_m D v (injectTest f)).comp (M.prefix_m n)

theorem shortFlight_eq (n : ℕ) :
    (∫ q,M.shortFlight D v f n q ∂M.geometry)=(M.shorter n).seaPair D v (injectTest f) := by
  rw [seaPair,←M.prefix_law n,integral_map (M.prefix_m n).aemeasurable
    ((M.shorter n).seaForm_m ..).aestronglyMeasurable]
  rfl

theorem shortFlight_values (n : ℕ) (q : M.History) :
    M.shortFlight D v f n q=conj (v (M.endAt 0 q))*((M.shorter n).hold (M.prefixAt q n).1:ℂ)*
      (M.shorter n).seaVac D (M.prefixAt q n)*
      injectTest f (M.endAt (M.shorter n).T q) := by
  rw [shortFlight,seaForm,seaAmp,entrance_value,
    M.prefix_values q n (left_mem_Icc.mpr (M.shorter n).ht.le),
    M.prefix_values q n (right_mem_Icc.mpr (M.shorter n).ht.le)]

theorem shortFlight_dom :
    ∃ R : M.History→ℝ,Integrable R M.geometry ∧ ∀ n,∀ᵐ q ∂M.geometry,
      ‖M.shortFlight D v f n q‖≤R q := by
  obtain ⟨_,_,i⟩:=M.roof_bound (M.T*M.seaRate D)
  refine ⟨_,((i v (Lp.const 2 stationary (1:ℂ))).1.mul_const ‖f‖),fun n=>?_⟩
  filter_upwards [M.test_here f (M.shorter n).T,M.one_here M.T,M.good_geo] with q hf ho h
  rw [M.shortFlight_values,hf,norm_mul,norm_mul,hold,strength,if_pos rfl,zero_mul,neg_zero,exp_zero,
    Complex.ofReal_one,mul_one,Complex.norm_conj,roof,ho,norm_one,mul_one,allowance,if_pos rfl]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (M.sea_prefix_bound D q h n) (norm_nonneg _))
    (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)

theorem shortFlight_point :
    ∀ᵐ q ∂M.geometry, Tendsto (fun n=>M.shortFlight D v f n q) atTop
      (𝓝 (inner ℂ (v (M.endAt 0 q)) (injectTest f (M.endAt 0 q)))) := by
  filter_upwards [M.test_here f 0,M.good_geo,
    ae_all_iff.mpr (fun n=>M.test_here f (M.shorter n).T)] with q hz h hall
  have c : Continuous (fun t=>M.endAt t q) := q.1.val.continuous.prodMk (M.angle_c q)
  have lim := ((f.continuous.comp c).continuousAt (x:=0)).tendsto.comp M.to_origin
  rw [hz,RCLike.inner_apply,mul_comm]
  have a:=(((M.prefix_gate q).const_mul (conj (v (M.endAt 0 q)))).mul
    (M.sea_prefix_limit D q h)).mul lim
  rw [mul_one,mul_one] at a
  exact a.congr fun n=>by rw [M.shortFlight_values,hall];rfl

end Model

end UV.OpticalMoment
