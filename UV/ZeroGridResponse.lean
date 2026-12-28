import UV.ZeroGridQuadrature
import UV.ZeroThermalPacket

/-! Uniform simultaneous limit for the thermal kernel itself. The response uses the heat inverse in both factors at exactly the same width. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Matrix.Norms.L2Operator
local instance instZeroGridResponseMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroGridResponseBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

variable {b c : Bool} {C D : ℝ} {f g : K → M} {n : ℕ}


open UV.HeatMaxwell UV.ThermalTrace
variable {m a : ℝ} (hm : 0<m) (ha : 0<a)
include hm ha

theorem block_difference (j l : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ v : Vertex l,Repeated true j A (v.block m a) := by
  obtain ⟨B,hB,H⟩ := grid_R j hm ha
  obtain ⟨D,hD,K'⟩ := grid_marks j l ha
  refine ⟨2^j*B*D,by positivity,fun v => ?_⟩
  have hc : Repeated true j D (v.contact a) := by
    let p := chordShift v.incoming v.transfers
    let F := fun t (k : K) => mark a v.directions (k+p t)
    refine repeated_average _ F ?_ (ae_of_all _ fun t => (K' _).shift (p t))
    apply (mark_continuous _ _).measurable.comp
    unfold p chordShift
    fun_prop
  exact (H.shift v.incoming).mul hc

def hot (m a : ℝ) (u : ConeUnitDirection) (p k : K) :=
  (transferVertex u 0 ![1,-1] p).block m a k -
    (transferVertex u 0 (fun _ : Fin 1 => 1) p).block m a k *
    (transferVertex u 1 (fun _ : Fin 1 => -1) p).block m a k

theorem hot_difference (j : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ (u : ConeUnitDirection) (p : K), Repeated true j A (hot m a u p) := by
  obtain ⟨B,hB,H⟩ := block_difference hm ha j 0
  obtain ⟨D,hD,K'⟩ := block_difference hm ha j 1
  refine ⟨D+2^j*B*B,by positivity,fun u p => ?_⟩
  have hh := (K' (transferVertex u 0 ![1,-1] p)).add
    ((H (transferVertex u 0 (fun _ : Fin 1 => 1) p)).mul
      (H (transferVertex u 1 (fun _ : Fin 1 => -1) p))).neg
  simpa only [hot,Pi.add_def,Pi.neg_def,Pi.mul_def,sub_eq_add_neg] using hh

omit hm ha in
theorem hot_trace (m a : ℝ) (u : ConeUnitDirection) (p k : K) :
    (spin (hot m a u p) k).re = thermalResponse m a u p k := by
  rw [spin,hot,Matrix.trace_sub]
  rfl

omit hm ha in
theorem real_error {d : ℝ} (hd : 0<d) (hu : d≤1)
    (H : Repeated true n C f) (y : K) :
    |d^4 * (∑' k,(spin f (boxMomentum d k+y)).re) -
        ∫ k,(spin f k).re| ≤ 8*C*4^n*d^n := by
  have hc := charge_error hd hu (H.shift y)
  have hi := (trace_cost H.box).1
  have hs := (trace_charge hd hu H.box y).1
  have e : series d (spin (fun k => f (k+y))) 0 = series d (spin f) y := by
    unfold series
    simp only [add_zero]
    rfl
  change ‖series d (spin (fun k => f (k+y))) 0 - ∫ k,spin f (k+y)‖ ≤ _ at hc
  rw [e,integral_add_right_eq_self] at hc
  have he := (Complex.abs_re_le_norm _).trans hc
  have hh : (∫ k,(spin f k).re) = (∫ k,spin f k).re := integral_re hi
  rw [series,Complex.sub_re,Complex.smul_re,smul_eq_mul,Complex.re_tsum hs,←hh,mul_pow] at he
  exact he.trans_eq (by ring)

theorem hot_error (j : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ d : ℝ,0<d → d≤1 → ∀ (u : ConeUnitDirection) (p y : K),
      |d^4 * (∑' k,thermalResponse m a u p (boxMomentum d k+y)) -
        ∫ k,thermalResponse m a u p k| ≤ A*d^j := by
  obtain ⟨B,hB,H⟩ := hot_difference hm ha j
  refine ⟨8*B*4^j,by positivity,?_⟩
  intro d hd hu u p y
  simpa only [hot_trace] using real_error hd hu (H u p) y

end UV.ChargedGrid