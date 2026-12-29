import UV.OpticalEndpointInfiniteInstant
import UV.OpticalEndpointInfiniteTransverse

/-! The scalar ends are the path-dependent interval primitives, including those at boundary insertions. Parseval is applied before taking the two ends together. -/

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


open ContinuousLoop

open private UV.MovingChargedDepth.scalar_end_square from UV.MovingIntervalFourier

def cutScalar (h : ℝ) (s : Bool) (p : M.Path) (t : ℝ) (k : Spatial) (ν : ℝ) :=
  (instantaneous h s ‖k‖:ℂ)*scalarEnd (M.aperture p) 0 t ν k

def scalarLimit (h : ℝ) := 2*π*M.instantPrice h
theorem scalar_limit_pos (h : ℝ) : 0<M.scalarLimit h :=
  mul_pos (by positivity) (M.instant_price_positive _)

theorem cut_scalar {h : ℝ} (hh : 0<h) (hl : h≤1) {p : M.Path} (hp : M.inside p)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (s : Bool) (k : Spatial) :
    (∫⁻ ν,‖M.cutScalar h s p t k ν‖ₑ^2)≤
      ENNReal.ofReal (M.scalarLimit h*M.widened.size p) := by
  let c:=instantaneous h s ‖k‖
  let f (u:ℝ):=exp (-2*M.aperture p u*‖k‖)
  have i : Integrable f M.slab := by
    have m : Measurable f :=
      (((measurable_const.mul (M.aperture_m p)).mul_const _)).exp
    apply Integrable.of_bound m.aestronglyMeasurable 1
    filter_upwards with u
    unfold f
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (M.width_nn _)) (norm_nonneg _))
  obtain ⟨u,e⟩:=UV.MovingChargedDepth.scalar_end_square (M.aperture p) (M.aperture_m p)
    (fun _=>M.width_nn _) 0 t k
  have w : c^2*(∫ x in Ioc 0 t,f x)≤M.instantPrice h*M.widened.size p := by
    have a:= M.instant_price_positive h
    refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set i
      (ae_of_all _ fun _=>(exp_nonneg _)) (Filter.Eventually.of_forall (fun _ h=>Ioc_subset_Ioc_right ht.2 h))) (sq_nonneg _)) ?_
    rw [←integral_const_mul]
    refine (integral_mono_ae (i.const_mul _) ((M.widened.demand_int p).const_mul (M.instantPrice h))
      ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact M.instant_payment hh hl (M.inside_point hp (Ioc_subset_Icc_self hx)) (norm_nonneg k) s
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ a.le
    have d : (∫ x,M.widened.demand p x ∂M.slab)=M.widened.B p :=
      (intervalIntegral.integral_of_le M.ht.le).symm
    rw [d]
    exact M.widened.size_B p
  simp_rw [←ofReal_norm_eq_enorm,← ENNReal.ofReal_pow (norm_nonneg _),cutScalar,norm_mul,
    mul_pow,Complex.norm_real,Real.norm_of_nonneg (instant_nn _ _ (norm_nonneg _))]
  rw [←ofReal_integral_eq_lintegral_ofReal (u.const_mul (c^2))
    (ae_of_all _ fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)),integral_const_mul,e,
    uIoc_of_le ht.1,scalarLimit,mul_left_comm, mul_assoc (2*π)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left w (by positivity))

end Model

end UV.OpticalMoment
