import UV.OpticalEndpointCircleBisection
import UV.OpticalEndpointCircleSplit
import UV.OpticalEndpointNormalization

/-! The time-changed angle on the same radial path. We use a Haar endpoint at the right end and subtract the final Brownian value. This orientation is convenient for sewing. -/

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
def half : Model := { M with T:=M.T/2, ht:=half_pos M.ht }
abbrev Theta := CircleClock.Angle
abbrev History := M.Path × Curve × Theta
abbrev Polar := ℝ × Theta
abbrev stationary : Measure Polar := UV.OpticalMoment.law.prod haar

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

def index (p : M.Path) (t : ℝ) := stamp (M.clock p M.T) (M.clock p (M.clip t))
theorem index_c (p : M.Path) : Continuous (M.index p) :=
  (stamp_c _).comp ((M.clock_c p).comp_continuous (cap_c M.T) (M.clip_in))

theorem chart {D E F G : Type} [MeasurableSpace D] [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace G] {f : E→F→G} {g : D→E} {k : D→F}
    (h : Measurable (Function.uncurry f)) (m : Measurable g) (n : Measurable k) :
    Measurable (fun x=>f (g x) (k x)) := h.comp (m.prodMk n)

theorem period_m : Measurable (fun p : M.Path=>M.clock p M.T) :=
  chart (f:=M.clock) (g:=fun p=>p) (k:=fun _=>M.T) M.clock_m measurable_id measurable_const

theorem index_m : Measurable (Function.uncurry M.index) := by
  have e : Measurable (fun p : M.Path × ℝ=>M.clock p.1 (M.clip p.2)) :=
    chart (f:=M.clock) (g:=Prod.fst) (k:=fun p : M.Path × ℝ=>M.clip p.2) M.clock_m measurable_fst (M.clip_m.comp measurable_snd)
  exact stamp_m.comp ((M.period_m.comp measurable_fst).prodMk e)

theorem index_exact (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) :
    (M.index p t:ℝ)=M.clock p t/M.clock p M.T := by
  rw [index,M.clip_self ht]
  exact stamp_value (M.cycle p) (M.clock_range p ht)

theorem index_finish (p : M.Path) : M.index p M.T=1 := by
  apply Subtype.ext
  rw [M.index_exact p (right_mem_Icc.mpr M.ht.le),div_self (M.cycle p).ne']
  rfl

def liftAngle (q : M.History) (t : ℝ) := q.2.1 (M.index q.1 t)-q.2.1 1
def angle (q : M.History) (t : ℝ) : Theta := q.2.2 + (M.liftAngle q t : Theta)
def location (q : M.History) (t : ℝ) : Polar := (q.1.val t,M.angle q t)
def endAt (t : ℝ) (q : M.History) := M.location q t

theorem lift_m : Measurable (Function.uncurry M.liftAngle) := by
  have e : Measurable (fun q : M.History × ℝ=>M.index q.1.1 q.2) :=
    chart (f:=M.index) (g:=fun q : M.History × ℝ=>q.1.1) (k:=Prod.snd) M.index_m measurable_fst.fst measurable_snd
  have a : Measurable (fun q : M.History × ℝ=>q.1.2.1) := measurable_fst.snd.fst
  exact (continuous_eval.measurable.comp (a.prodMk e)).sub ((continuous_eval_const 1).measurable.comp a)

theorem project_c : Continuous (fun x : ℝ=>(x:Theta)) := continuous_quotient_mk'

theorem angle_m : Measurable (Function.uncurry M.angle) :=
  measurable_fst.snd.snd.add (project_c.measurable.comp M.lift_m)

theorem angle_c (q : M.History) : Continuous (M.angle q) :=
  continuous_const.add (project_c.comp
    ((q.2.1.continuous.comp (M.index_c q.1)).sub continuous_const))

theorem end_m (t : ℝ) : Measurable (M.endAt t) :=
  ((observe t).comp measurable_fst).prodMk (M.angle_m.comp (show Measurable (fun q : M.History=>(q,t)) from measurable_id.prodMk measurable_const))

theorem finish (q : M.History) : M.endAt M.T q=(q.1.val M.T,q.2.2) := by
  simp [endAt,location,angle,liftAngle,M.index_finish]

def shift (l : ℤ) (q : M.History) (t : ℝ) := fourier l (M.angle q t)
theorem shift_c (l : ℤ) (q : M.History) : Continuous (M.shift l q) :=
  (fourier (T:=2*π) l).continuous.comp (M.angle_c q)
theorem shift_m (l : ℤ) : Measurable (Function.uncurry (M.shift l)) :=
  (fourier (T:=2*π) l).continuous.measurable.comp M.angle_m
theorem shift_unit (l : ℤ) (q : M.History) (t : ℝ) : ‖M.shift l q t‖=1 := by
  rw [shift,fourier_apply]
  exact Circle.norm_coe _

end Model

end UV.OpticalMoment
