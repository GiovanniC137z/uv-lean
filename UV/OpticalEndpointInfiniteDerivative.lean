import UV.OpticalEndpointInfiniteStrip
import UV.OpticalEndpointInfiniteToll

/-! Spatial derivatives in arbitrary moving unit directions. The physical heat lapse is used inside each differentiated symbol. -/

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

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
open UV.FixedShell

theorem joint_mark (F : Spatial→V) (h : ContDiff ℝ ∞ F) (L : V→L[ℝ] ℂ) :
    Continuous (fun q : Spatial × (Fin d→Spatial)=>
      L (iteratedFDeriv ℝ d F q.1 q.2)) := by
  have e : ContDiff ℝ d F := h.of_le (by exact_mod_cast le_top)
  exact L.continuous.comp (continuous_eval.comp
    ((e.continuous_iteratedFDeriv'.comp continuous_fst).prodMk continuous_snd))

theorem translated_mark_m {Ω : Type} [MeasurableSpace Ω]
    (F : Spatial→V) (h : ContDiff ℝ ∞ F) (L : V→L[ℝ] ℂ) {r : Ω→ℝ} {x : Ω→Spatial}
    {u : Ω→Directions d} (hr : Measurable r) (hx : Measurable x) (hu : Measurable u) :
    Measurable (fun q=>L (mark (M.zoomSymbol F (r q)) (u q) (x q))) := by
  have m : Measurable M.loss := (M.pulse_cont.measurable.inv).pow_const _
  have a := M.pulse_cont.measurable.comp hr
  have y : Measurable (fun q=>fun i=>(u q i).val) :=
    measurable_pi_lambda _ fun i=>((measurable_pi_apply i).comp hu).subtype_val
  simp only [M.zoom_mark F h,map_smul]
  exact ((m.comp hr).mul (a.pow_const d)).smul
    ((joint_mark F h L).measurable.comp ((a.smul hx).prodMk y))

theorem marked_power {c n : ℕ} (h : c≤d) (b : c≤2*n)
    {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    M.pulse r^d/(M.share (M.slice n) r)^c≤M.sliceLoss n r := by
  have p:=M.pulse_pos hr.1
  have a:=rpow_pos_of_pos hr.1 (M.slice n)
  refine le_trans (b:=M.pulse r^c/(M.share (M.slice n) r)^c)
    (div_le_div_of_nonneg_right (pow_le_pow_of_le_one p.le (M.comparison hr).2.2 h)
      (pow_nonneg (M.share_pos hr.1 _).le _)) ?_
  rw [share,mul_pow,div_mul_eq_div_div_swap,div_self (pow_pos p _).ne',one_div,←inv_pow]
  exact M.extra_mono n c b hr

end Model

end UV.OpticalMoment
