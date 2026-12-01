import UV.WilsonChargePhysicalCycles
import UV.WilsonChargePhysicalLoopOrders
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! The logarithm of the regularized determinant as a function of the
whole Hilbert–Schmidt kernel. Its derivatives in real electric charge
are finite sums over labelled partitions and cyclically ordered visits. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Finset MeasureTheory
open scoped Topology

def cycleSeries (I : Type*) : FormalMultilinearSeries ℝ (HSKernel I) ℂ
  | 0 => 0
  | 1 => 0
  | n+2 => (-(-1:ℂ)^(n+2)/((n:ℂ)+2)) • mixedVisitTrace I n

theorem cycle_radius (I : Type*) : 1≤(cycleSeries I).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound (r:=1) _ 1
  intro n
  simp only [NNReal.coe_one,one_pow,mul_one]
  match n with
  | 0 | 1 => simp [cycleSeries]
  | n+2 =>
    have bd : ‖-(-1:ℂ)^(n+2)/((n:ℂ)+2)‖≤1 := by
      rw [norm_div,norm_neg,norm_pow,norm_neg,norm_one,one_pow]
      have eq : (n:ℂ)+2=((n+2:ℕ):ℂ) := by push_cast; ring
      rw [eq,Complex.norm_natCast]
      exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
    rw [cycleSeries,norm_smul]
    exact (mul_le_one₀ bd (norm_nonneg _) (mixed_visit_trace_norm I n))

variable {I : Type*} [DecidableEq I]

theorem cycle_exp (a : HSKernel I) (small : ‖a‖<1) :
    hsDet a=Complex.exp ((cycleSeries I).sum a) := by
  let A := matrixEntry a
  let h := matrix_entry_square a
  let T := fullMatrixOperator A h
  have sq : (∑' q : I×I, ‖A q.1 q.2‖^2)=‖a‖^2 := by
    simpa [A,matrixEntry] using (lp.hasSum_norm (p:=2) (by norm_num) a).tsum_eq
  have op := full_matrix_op_norm A h
  rw [sq,Real.sqrt_sq (norm_nonneg _)] at op
  have step := small_visit_series (modeBasis I) T (full_matrix_hilbert_schmidt A h) 0 1
    (by simpa [T] using op.trans_lt small)
  have eq (j : ℕ) : (1:ℂ)^j*connectedVisitCoefficient (modeBasis I) T 0 j=(cycleSeries I j) (fun _ => a) := by
    match j with
    | 0 | 1 => simp [cycleSeries,connectedVisitCoefficient]
    | n+2 =>
      simp only [one_pow,one_mul,cycleSeries,ContinuousMultilinearMap.smul_apply,smul_eq_mul,connectedVisitCoefficient,
        T,closed_visit_trace,mixed_visit_trace_paths]
      change _ = _ * ∑' k : Fin (n+2)→I,closedVisitPath A k
      ring
  simpa only [connectedVisitWeight,one_mul,Complex.exp_zero,neg_one_smul,eq,FormalMultilinearSeries.sum,
    T,A,hsDet,fredholmWeight] using step.2

theorem cycle_sum_origin (I : Type*) : (cycleSeries I).sum 0=0 :=
  ((cycleSeries I).hasFPowerSeriesOnBall (zero_lt_one.trans_le (cycle_radius I))).coeff_zero (fun _ => 0) |>.symm

/-- This series is in the actual dressed matrix, with zero constant
and linear terms and the signed trace of each cycle of length at least two. -/
theorem log_hs_series : HasFPowerSeriesAt (fun a : HSKernel I => Complex.log (hsDet a)) (cycleSeries I) 0 := by
  let P := cycleSeries I
  have h := (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le (cycle_radius I))).hasFPowerSeriesAt
  have at0 : P.sum 0=0 := cycle_sum_origin I
  have im : Tendsto (fun a => (P.sum a).im) (𝓝 0) (𝓝 0) := by
    simpa [at0] using (Complex.continuous_im.tendsto (P.sum 0)).comp h.continuousAt
  apply h.congr
  filter_upwards [Metric.ball_mem_nhds (0 : HSKernel I) zero_lt_one,
    im.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with a ha him
  rw [cycle_exp a (by simpa [Metric.mem_ball] using ha),Complex.log_exp him.1 him.2.le]

/-- For a smooth real charge source through zero, the order-p connected
determinant response requires finitely many ordered partitions of p.
Each part gives precisely that order of derivative of the charged hop. -/
theorem log_hs_charge_jet (f : ℝ→HSKernel I) (p : ℕ) (hf : ContDiffAt ℝ p f 0) (zero : f 0=0) :
    iteratedDeriv p (fun e => Complex.log (hsDet (f e))) 0 =
      ∑ c : OrderedFinpartition p, ∑ σ : Equiv.Perm (Fin c.length),
        cycleSeries I c.length (fun j => iteratedDeriv (c.partSize (σ j)) f 0) := by
  have ⟨r,hr⟩ := log_hs_series (I:=I)
  rw [show (fun e => Complex.log (hsDet (f e)))=(fun a => Complex.log (hsDet a)) ∘ f from rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition (by rw [zero]; exact hr.analyticAt.contDiffAt) hf le_rfl,zero]
  exact sum_congr rfl fun c _ => hr.iteratedFDeriv_eq_sum_of_completeSpace _

end UV.WilsonCharge
