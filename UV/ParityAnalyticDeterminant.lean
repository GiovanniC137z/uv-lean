import UV.ParityAnalyticCoefficient
import UV.ParityAnalyticAnchor

/-! Regulated endpoint of the actual transverse source. The Fourier
trace was differentiated at fixed heat duration. The remaining
integral is a test of the original lower endpoint. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open UV.SectorPlane
open scoped RealInnerProductSpace
variable {n : ℕ} (G : Covariance n) (Q : ScalarMomentum) (u : UnitVector ScalarMomentum)

def determinantHeat (t : ℝ) := polarizationHeat Q u t*parityHeatPhase G.phase t
def detector (e : ℝ) := ∫ t in Ioi e,determinantHeat G Q u t

theorem mark_identity (x t : ℝ) :
    (∫ s in Ioo 0 1,parityFeynman s*Real.exp (-t*(parityFeynman s*x)))=portalMark (t*x) := by
  rw [portalMark,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  refine .of_forall fun s => ?_
  change parityFeynman s*Real.exp (-t*(parityFeynman s*x))=s*(1-s)*Real.exp (-(t*x)*(s*(1-s)))
  unfold parityFeynman
  rw [show -t*(s*(1-s)*x)= -(t*x)*(s*(1-s)) by ring]

variable (hq : Q≠0) (hQ : ⟪u.val,Q⟫=0)
include hq hQ

theorem determinant_formula {t : ℝ} (ht : 0<t) :
    determinantHeat G Q u t=parityHeatPolarization G.phase (‖Q‖^2) t/(2*Real.pi^2) := by
  rw [determinantHeat,polarization_value Q u hQ ht hq,parityHeatPolarization,
    integral_mul_const,mark_identity]
  field_simp

theorem detector_value {e : ℝ} (he : 0<e) :
    IntegrableOn (determinantHeat G Q u) (Ioi e) ∧ detector G Q u e=G.bare (‖Q‖^2) e := by
  have hh : 0<‖Q‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have h := (heat_cutoff G.measurable G.bound hh he).1
  have hc : determinantHeat G Q u =ᵐ[volume.restrict (Ioi e)]
      fun t => parityHeatPolarization G.phase (‖Q‖^2) t/(2*Real.pi^2) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
      determinant_formula G Q u hq hQ (he.trans ht)
  refine ⟨(h.div_const _).congr hc.symm,?_⟩
  rw [detector,integral_congr_ae hc,integral_div,Covariance.bare]

def analyticResponse (a : ℝ) (z : ℂ) :=
  continuation G.phase a z/((2*Real.pi^2:ℝ):ℂ)

omit hq hQ in
theorem response_analytic {a : ℝ} (ha : 0<a) {z : ℂ} {D : ℝ} (hz : Guard z D) :
    DifferentiableAt ℂ (analyticResponse G a) z := by
  obtain ⟨_,hc⟩ := guard_real ha
  exact (continuation_diff G.measurable G.bound hc hz).div_const _

theorem anchored_source (P : ScalarMomentum) (v : UnitVector ScalarMomentum)
    (hp : P≠0) (hP : ⟪v.val,P⟫=0) :
    Tendsto (fun e => ((detector G Q u e-detector G P v e:ℝ):ℂ)) (𝓝[>] 0)
      (𝓝 (analyticResponse G (‖P‖^2) (‖Q‖^2:ℝ))) := by
  refine (anchor_limit G (sq_pos_of_pos (norm_pos_iff.mpr hq))
    (sq_pos_of_pos (norm_pos_iff.mpr hp))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  rw [(detector_value G Q u hq hQ he).2,(detector_value G P v hp hP he).2]

end UV.ParityFinish
