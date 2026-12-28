import UV.ZeroStableJet
import UV.ZeroPhysicalTranslation
import UV.ZeroJetIntegral

/-! Physical probes at fixed positive width. No derivative in the
Maxwell sample is needed. All bounds are uniform in the original
Wilson field, with no charge restriction. -/

noncomputable section
open MeasureTheory Filter Real UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open UV.BoundedHop UV.WilsonCharge UV.CellSpectrum
open scoped RealInnerProductSpace ContDiff Topology
namespace UV.PhysicalShift

set_option maxHeartbeats 1400000

local notation "V" => OSFourSpace
variable (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0 < σ) (F G : UV.BoundedHop.Field) (w : ℝ)

open UV.ChargeGrowth

variable {I : Type} [Countable I] [DecidableEq I] (d : HilbertBasis I ℂ (SpinSpace b))
  (m : ℝ) {X : Type} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
  (B : X → UV.BoundedHop.Field)
  (meas : ∀ w t, AEStronglyMeasurable
    (fun x => shiftedValue b hs F (B x) w d m t) P)

def meanValue (P : Measure X) (w t : ℝ) :=
  ∫ x, shiftedValue b hs F (B x) w d m t ∂P

omit [MeasurableSpace X] [IsProbabilityMeasure P] in
theorem uniform_probe (w : ℝ) :
    Jets (fun _ : X => (1:ℝ)) (fun x => shiftedValue b hs F (B x) w d m) :=
  ⟨fun x => value_smooth b hs F (B x) w d m,fun n =>
    bounded_rate (fun x t => value_bound b hs F (B x) w d m n t)⟩

include meas

theorem mean_smooth (w : ℝ) :
    ContDiff ℝ ∞ (meanValue b hs F d m B P w) ∧
    ∀ n t, ‖iteratedDeriv n (meanValue b hs F d m B P w) t‖ ≤ probeCost b hs m F.M n := by
  have hj := uniform_probe b hs F d m B w
  have hJ (t) : AEStronglyMeasurable (fun x => shiftedValue b hs F (B x) w d m t * (1:ℂ)) P := by
    simpa only [mul_one] using meas w t
  obtain ⟨hc,h⟩ := mean_jets (J := fun _ => (1:ℂ)) hj hJ (fun _ => integrable_const _)
  simp only [mul_one] at hc h
  refine ⟨hc,fun n t => ?_⟩
  change ‖iteratedDeriv n (fun t => ∫ x, shiftedValue b hs F (B x) w d m t ∂P) t‖ ≤ _
  rw [h]
  simpa [Measure.real_def] using
    (norm_integral_le_of_norm_le_const (μ:=P)
      (ae_of_all _ (fun x => value_bound b hs F (B x) w d m n t)))

theorem mean_continuous (t : ℝ) :
    Continuous (fun w => meanValue b hs F d m B P w t) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hc (x : X) : Continuous (fun r => shiftedValue b hs F (B x) r d m t) := by
    simp_rw [fun r => probe_swap b hs F (B x) r t d m]
    exact (value_smooth b hs (B x) F t d m).continuous
  exact tendsto_integral_filter_of_dominated_convergence
    (fun _ => probeCost b hs m F.M 0) (F:=fun r x => shiftedValue b hs F (B x) r d m t)
    (.of_forall fun r => meas r t)
    (.of_forall fun r => ae_of_all _ fun x => by
      simpa only [iteratedDeriv_zero] using value_bound b hs F (B x) r d m 0 t)
    (integrable_const _) (ae_of_all _ fun x => (hc x).tendsto w)

theorem mean_variations (n : ℕ) (t : ℝ) :
    Continuous (fun w => iteratedDeriv n (meanValue b hs F d m B P w) t) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hc := mean_smooth b hs F d m B meas
  exact stable_jets (meanValue b hs F d m B P) _ (fun r => (hc r).1)
    (hc w).1 _ (fun r => (hc r).2) (hc w).2
    (fun x => (mean_continuous b hs F d m B meas x).tendsto w) n t

end UV.PhysicalShift