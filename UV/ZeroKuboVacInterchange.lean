import UV.ZeroKuboVacFast
import Mathlib.Analysis.Normed.Group.Tannery

/-! An L¹ limit of uniformly summable real series, derived from the finite-word L¹ limits on the same probability space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {b : ℕ → ℝ} {f : ℕ → ℕ → X → ℝ} (hb : Summable b)
    (hi : ∀ n k,Integrable (f n k) μ) (hf : ∀ n k x,‖f n k x‖≤b k)

include hb hi hf in
theorem interchange (ht : ∀ k,Tendsto (fun n => ∫ x,‖f n k x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖∑' k,f n k x‖ ∂μ) atTop (𝓝 0) := by
  have hp (n k) : ‖∫ x, ‖f n k x‖ ∂μ‖ ≤ b k := by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_mono (hi n k).norm (integrable_const _) (hf n k)).trans_eq
      (by simp [integral_const,measureReal_def])
  have h := tendsto_tsum_of_dominated_convergence (f:=fun n k => ∫ x,‖f n k x‖ ∂μ)
    (g:=fun _ => 0) hb ht (Eventually.of_forall hp)
  rw [tsum_zero] at h
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ h
  intro n
  let v := fun k x => ‖f n k x‖
  have hv (x) : Summable (fun k => v k x) := hb.of_norm_bounded
    (fun k => by rw [show v k x=‖f n k x‖ from rfl,norm_norm];exact hf ..)
  have hv' : Summable (fun k => ∫ x, ‖v k x‖ ∂μ) := by
    simp only [v,norm_norm]
    exact hb.of_norm_bounded (hp n)
  rw [integral_tsum_of_summable_integral_norm (F:=v) (fun k => (hi n k).norm) hv']
  have hm : AEStronglyMeasurable (fun x => ∑' k,v k x) μ :=
    aestronglyMeasurable_of_tendsto_ae (f:=fun s x => ∑ i∈s,v i x)
      (atTop : Filter (Finset ℕ)) (fun s => (integrable_finset_sum _ fun i _ =>
        (hi n i).norm).aestronglyMeasurable) (ae_of_all _ fun x => (hv x).hasSum)
  have hu : Integrable (fun x => ∑' k,v k x) μ :=
    (integrable_const _).mono' hm (ae_of_all _ fun x =>
      (norm_tsum_le_tsum_norm (hv x).norm).trans ((hv x).norm.tsum_le_tsum
        (fun k => by rw [show v k x=‖f n k x‖ from rfl,norm_norm];exact hf ..) hb))
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hu
    (ae_of_all _ fun x => norm_tsum_le_tsum_norm (hv x))

end UV.SlabPhoton.Vacuum
