import UV.OpticalEndpointJoint

/-! Angular sectors in the quartic metric. The stationary ground conjugation and its inverse are explicit, including the neutral ground exponential and both complex endpoint values. -/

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

def read (v : RadialL2) (r : ℝ) := v r / (unitWave r:ℂ)

theorem read_m (v : RadialL2) : Measurable (read v) :=
  (Lp.stronglyMeasurable v).measurable.div (Complex.measurable_ofReal.comp UV.OpticalMoment.wave_m)
theorem read_norm (v : RadialL2) (r : ℝ) : ‖read v r‖=ratio v r := by
  rw [read,norm_div,Complex.norm_real,Real.norm_eq_abs,ratio]

def clock (p : M.Path) (s : ℝ) := ∫ t in (0:ℝ)..s,(p.val t)⁻¹^8
def angular (j : ℤ) (p : M.Path) := exp (-(energy*M.T+(j:ℝ)^2*M.clock p M.T))

theorem clock_m : Measurable (Function.uncurry M.clock) := by
  unfold clock
  apply Flow.moving_integral measurable_const measurable_snd
  have u : Measurable (fun q : (M.Path × ℝ) × ℝ=>q.1.1.val q.2) :=
    M.eval_m measurable_fst.fst measurable_snd
  exact u.inv.pow_const (8:ℕ)

theorem clock_c (p : M.Path) :
    ContinuousOn (M.clock p) (Icc (0:ℝ) M.T) := by
  have c : ContinuousOn (fun t=>(p.val t)⁻¹^8) (Icc (0:ℝ) M.T) :=
    (p.val.continuous.continuousOn.inv₀ (fun t h=>(p.property t h).ne')).pow _
  rw [←uIcc_of_le M.ht.le]
  apply intervalIntegral.continuousOn_primitive_interval
  rw [uIcc_of_le M.ht.le]
  exact c.integrableOn_Icc

theorem clock_pos (p : M.Path) : 0≤M.clock p M.T :=
  intervalIntegral.integral_nonneg M.ht.le fun t _=>by positivity

theorem speed (p : M.Path) : ContinuousOn (fun t=>(p.val t)⁻¹^8) (Icc (0:ℝ) M.T) :=
  (p.val.continuous.continuousOn.inv₀ (fun t h=>(p.property t h).ne')).pow _

theorem speed_int (p : M.Path) {u v : ℝ} (hu : u∈Icc (0:ℝ) M.T) (hv : v∈Icc (0:ℝ) M.T) :
    IntervalIntegrable (fun t=>(p.val t)⁻¹^8) volume u v :=
  ((M.speed p).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

theorem cycle (p : M.Path) : 0<M.clock p M.T := by
  have a : 0<p.val 0 := p.property _ (left_mem_Icc.mpr M.ht.le)
  exact intervalIntegral.integral_pos M.ht (M.speed p) (fun _ _=>by positivity)
    ⟨0,left_mem_Icc.mpr M.ht.le,by positivity⟩

theorem clock_order (p : M.Path) : MonotoneOn (M.clock p) (Icc (0:ℝ) M.T) := by
  intro u hu v hv huv
  exact intervalIntegral.integral_mono_interval le_rfl hu.1 huv (ae_of_all _ fun t=>by positivity)
    (M.speed_int p (left_mem_Icc.mpr M.ht.le) hv)

theorem clock_zero (p : M.Path) : M.clock p 0=0 := by rw [clock,intervalIntegral.integral_same]

theorem clock_range (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) :
    M.clock p t ∈ Icc (0:ℝ) (M.clock p M.T) :=
  ⟨(M.clock_zero p).symm.le.trans (M.clock_order p (left_mem_Icc.mpr M.ht.le) ht ht.1),
    M.clock_order p ht (right_mem_Icc.mpr M.ht.le) ht.2⟩

theorem angular_m (j : ℤ) : Measurable (M.angular j) :=
  (measurable_const.add (measurable_const.mul
    (M.clock_m.comp (measurable_id.prodMk measurable_const)))).neg.exp

theorem angular_bound (j : ℤ) (p : M.Path) : 0<M.angular j p ∧ M.angular j p≤1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (mul_nonneg (sq_nonneg _) M.ht.le)
    (mul_nonneg (sq_nonneg _) (M.clock_pos p))))⟩

def external (v w : RadialL2) (j : ℤ) (p : M.Path) :=
  conj (read v (p.val 0)) * (M.angular j p:ℂ) * read w (p.val M.T)

theorem external_m (v w : RadialL2) (j : ℤ) : Measurable (M.external v w j) :=
  ((continuous_star.measurable.comp ((read_m v).comp (observe 0))).mul
    (Complex.measurable_ofReal.comp (M.angular_m j))).mul ((read_m w).comp (observe M.T))

theorem external_bound (v w : RadialL2) (j : ℤ) (p : M.Path) :
    ‖M.external v w j p‖ ≤ ratio v (p.val 0)*ratio w (p.val M.T) := by
  rw [external,norm_mul,norm_mul,Complex.norm_conj,read_norm,read_norm,Complex.norm_real,
    Real.norm_of_nonneg (M.angular_bound j p).1.le]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (ratio_nn _ _) (M.angular_bound j p).2) (ratio_nn _ _)

end Model

end UV.OpticalMoment
