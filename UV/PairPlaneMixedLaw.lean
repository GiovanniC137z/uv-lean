import UV.PairPlaneMixedDensity

/-! Tonelli for the actual joint measure, before summing the finitely many simplex dimensions. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}
variable {δ : Type} [Fintype δ]
    (T : Momentum →ₗᵢ[ℝ] WilsonBallSpace δ) (L m : ℝ)

abbrev Point (j n : ℕ) := Times n × Times j × Momentum

def law (j n : ℕ) (t : ℝ) : Measure (Point j n) :=
  (cube (Fin n)).prod ((volume.restrict (simplex j t)).prod volume)

def eval (a : Axes n) (q : Wave n) (t : ℝ) (x : Point j n) :=
  density T L m a q t x.1 x.2.1 x.2.2

theorem eval_continuous (j : ℕ) (a : Axes n) (q : Wave n) (t : ℝ) :
    Continuous (eval (j:=j) T L m a q t) := by
  unfold eval density vertex
  apply Continuous.mul continuous_const
  refine continuous_finset_sum _ fun v _ => ?_
  have h := (insertion_continuous a q v).comp
    (show Continuous (fun p : Point j n => (t,p)) by fun_prop)
  simp only [Function.comp_def] at h
  exact h

theorem eval_lintegral (a : Axes n) (q : Wave n) (t : ℝ) (j : ℕ) :
    (∫⁻ x, ‖eval T L m a q t x‖ₑ ∂law j n t) =
      ∫⁻ θ, amount (j:=j) t (density T L m a q t θ) ∂cube (Fin n) := by
  have h := (eval_continuous T L m j a q t).measurable.enorm
  rw [law,lintegral_prod _ h.aemeasurable]
  apply lintegral_congr
  intro θ
  have hh : Measurable (fun p : Times j × Momentum => ‖eval T L m a q t (θ,p)‖ₑ) :=
    h.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ hh.aemeasurable

theorem eval_bound (a : Axes n) (q : Wave n) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (∫⁻ x, ‖eval T L m a q t x‖ₑ ∂law j n t) ≤
      ENNReal.ofReal (vertexPrice j n * exp (-(m^2)*t) * (t^n/t^2) * demand T L q) := by
  rw [eval_lintegral]
  have h := lintegral_mono (μ:=cube (Fin n)) fun θ => density_amount T L m a q ht θ j
  rwa [lintegral_const,measure_univ,mul_one] at h

theorem eval_integrable (a : Axes n) (q : Wave n) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Integrable (eval T L m a q t) (law j n t) :=
  ⟨(eval_continuous T L m j a q t).aestronglyMeasurable,
    lt_of_le_of_lt (eval_bound T L m a q ht j) ENNReal.ofReal_lt_top⟩

end UV.PairPlane.Rooted
