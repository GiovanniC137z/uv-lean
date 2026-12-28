import UV.OpticalEndpointGapShort
import UV.OpticalEndpointCirclePrefixProduct

/-! On the common probability space the dyadic transfers converge weakly on every bounded continuous terminal test. All endpoint representatives are changed only on pullbacks of null sets. -/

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

abbrev Test := BoundedContinuousFunction Polar ℂ
def injectTest := BoundedContinuousFunction.toLp 2 stationary ℂ (E:=ℂ)

theorem test_here (f : Test) (t : ℝ) :
    ∀ᵐ q ∂M.geometry,(injectTest f) (M.endAt t q)=f (M.endAt t q) := by
  have h : ∀ᵐ a ∂M.geometry.map (M.endAt t), (injectTest f) a=f a := by
    rw [M.here t]
    exact BoundedContinuousFunction.coeFn_toLp 2 stationary ℂ f
  exact ae_of_ae_map (M.end_m t).aemeasurable h

theorem one_here (t : ℝ) :
    ∀ᵐ q ∂M.geometry,(Lp.const 2 stationary (1:ℂ)) (M.endAt t q)=1 := by
  have h : ∀ᵐ a ∂M.geometry.map (M.endAt t), (Lp.const 2 stationary (1:ℂ)) a=1 := by
    rw [M.here t]
    exact Lp.coeFn_const 2 stationary (1:ℂ)
  exact ae_of_ae_map (M.end_m t).aemeasurable h

variable (l : ℤ) (N : ℕ) (v : State) (f : Test)

def shortForm (n : ℕ) (q : M.History) :=
  (M.shorter n).amplitude l N v (injectTest f) (M.prefixAt q n)
theorem short_m (n : ℕ) : Measurable (M.shortForm l N v f n) :=
  ((M.shorter n).amplitude_m l N v (injectTest f)).comp (M.prefix_m n)

theorem short_eq (n : ℕ) :
    (∫ q,M.shortForm l N v f n q ∂M.geometry)=(M.shorter n).pairing l N v (injectTest f) := by
  rw [pairing,←M.prefix_law n,integral_map (M.prefix_m n).aemeasurable
    ((M.shorter n).amplitude_m ..).aestronglyMeasurable]
  rfl

theorem short_values (n : ℕ) (q : M.History) :
    M.shortForm l N v f n q=conj (v (M.endAt 0 q))*((M.shorter n).hold (M.prefixAt q n).1:ℂ)*
      (M.shorter n).stock l N (M.prefixAt q n)*
      injectTest f (M.endAt (M.shorter n).T q) := by
  rw [shortForm,amplitude,halfAmp,entrance_value,
    M.prefix_values q n (left_mem_Icc.mpr (M.shorter n).ht.le),
    M.prefix_values q n (right_mem_Icc.mpr (M.shorter n).ht.le)]

theorem short_dominated :
    ∃ R : M.History→ℝ,Integrable R M.geometry ∧ ∀ n,∀ᵐ q ∂M.geometry,
      ‖M.shortForm l N v f n q‖≤R q := by
  cases cal with
  | true =>
    obtain ⟨c,_,b⟩:=M.prefix_bound l N
    obtain ⟨_,_,i⟩:=M.roof_bound c
    refine ⟨_,((i v (Lp.const 2 stationary (1:ℂ))).1.mul_const ‖f‖),fun n=>?_⟩
    filter_upwards [M.test_here f (M.shorter n).T,M.one_here M.T,M.good_geo] with q hf ho h
    rw [M.short_values,hf,norm_mul,norm_mul,hold,strength,if_pos rfl,zero_mul,neg_zero,exp_zero,
      Complex.ofReal_one,mul_one,Complex.norm_conj,roof,ho,norm_one,mul_one,allowance,if_pos rfl]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (b q h n) (norm_nonneg _))
      (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  | false =>
    obtain ⟨K,k,b⟩:=M.gapped_prefix l N
    have m:Integrable (fun q=>‖v (M.endAt 0 q)‖) M.geometry := by
      have i:Integrable (fun x=>‖v x‖) (M.geometry.map (M.endAt 0)) := by
        rw [M.here]
        exact ((Lp.memLp v).integrable (by norm_num)).norm
      exact i.comp_measurable (M.end_m _)
    refine ⟨_,((m.mul_const K).mul_const ‖f‖),fun n=>?_⟩
    filter_upwards [M.test_here f (M.shorter n).T,M.good_geo] with q hf h
    rw [M.short_values,hf,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
      Real.norm_of_nonneg ((M.shorter n).hold_pos _).le,mul_assoc ‖_‖]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (b q h n) (norm_nonneg _))
      (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)

theorem short_pointwise :
    ∀ᵐ q ∂M.geometry, Tendsto (fun n=>M.shortForm l N v f n q) atTop
      (𝓝 (inner ℂ (v (M.endAt 0 q)) (injectTest f (M.endAt 0 q)))) := by
  filter_upwards [M.test_here f 0,M.good_geo,
    ae_all_iff.mpr (fun n=>M.test_here f (M.shorter n).T)] with q hz h hall
  have c : Continuous (fun t=>M.endAt t q) := q.1.val.continuous.prodMk (M.angle_c q)
  have lim := ((f.continuous.comp c).continuousAt (x:=0)).tendsto.comp M.to_origin
  rw [hz,RCLike.inner_apply,mul_comm]
  have a:=(((M.prefix_gate q).const_mul (conj (v (M.endAt 0 q)))).mul
    (M.prefix_stock l N q h)).mul lim
  rw [mul_one,mul_one] at a
  exact a.congr fun n=>by rw [M.short_values,hall];rfl

end Model

end UV.OpticalMoment
