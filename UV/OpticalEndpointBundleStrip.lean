import UV.OpticalEndpointBundlePrefixCost

/-! On shrinking slabs the charged determinant tends to one. Bounded continuous endpoint tests permit dominated convergence against every square-integrable initial state. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

variable (S:Static)
variable (r:Rotor.Cell) (v:State) (f:Test)

def shortField (n : ℕ) (q : M.History) :=
  (M.shorter n).flatForm S r v (injectTest f) (M.prefixAt q n)
theorem shortField_m (n : ℕ) : Measurable (M.shortField S r v f n) :=
  ((M.shorter n).flatForm_m S r v (injectTest f)).comp (M.prefix_m n)

theorem shortField_eq (n : ℕ) :
    (∫ q,M.shortField S r v f n q ∂M.geometry)=(M.shorter n).flatPair S r v (injectTest f) := by
  rw [flatPair,←M.prefix_law n,integral_map (M.prefix_m n).aemeasurable
    ((M.shorter n).flatForm_m ..).aestronglyMeasurable]
  rfl

theorem shortField_values (n : ℕ) (q : M.History) :
    M.shortField S r v f n q=conj (v (M.endAt 0 q))*((M.shorter n).hold (M.prefixAt q n).1:ℂ)*
      (M.shorter n).flatDet S (M.prefixAt q n) r*
      injectTest f (M.endAt (M.shorter n).T q) := by
  rw [shortField,flatForm,flatAmp,entrance_value,
    M.prefix_values q n (left_mem_Icc.mpr (M.shorter n).ht.le),
    M.prefix_values q n (right_mem_Icc.mpr (M.shorter n).ht.le)]

theorem shortField_dom :
    ∃ R : M.History→ℝ,Integrable R M.geometry ∧ ∀ n,∀ᵐ q ∂M.geometry,
      ‖M.shortField S r v f n q‖≤R q := by
  obtain ⟨_,_,i⟩:=M.roof_bound (M.T*M.fieldRate S)
  refine ⟨_,((i v (Lp.const 2 stationary (1:ℂ))).1.mul_const ‖f‖),fun n=>?_⟩
  filter_upwards [M.test_here f (M.shorter n).T,M.one_here M.T,M.good_geo] with q hf ho h
  rw [M.shortField_values,hf,norm_mul,norm_mul,hold,strength,if_pos rfl,zero_mul,neg_zero,exp_zero,
    Complex.ofReal_one,mul_one,Complex.norm_conj,roof,ho,norm_one,mul_one,allowance,if_pos rfl]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (M.strip_bound S r q h n) (norm_nonneg _))
    (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)

theorem shortField_point :
    ∀ᵐ q ∂M.geometry, Tendsto (fun n=>M.shortField S r v f n q) atTop
      (𝓝 (inner ℂ (v (M.endAt 0 q)) (injectTest f (M.endAt 0 q)))) := by
  filter_upwards [M.test_here f 0,M.good_geo,
    ae_all_iff.mpr (fun n=>M.test_here f (M.shorter n).T)] with q hz h hall
  have c : Continuous (fun t=>M.endAt t q) := q.1.val.continuous.prodMk (M.angle_c q)
  have lim := ((f.continuous.comp c).continuousAt (x:=0)).tendsto.comp M.to_origin
  rw [hz,RCLike.inner_apply,mul_comm]
  have a:=(((M.prefix_gate q).const_mul (conj (v (M.endAt 0 q)))).mul
    (M.strip_limit S r q h)).mul lim
  rw [mul_one,mul_one] at a
  exact a.congr fun n=>by rw [M.shortField_values,hall];rfl

end Model

end UV.OpticalMoment
