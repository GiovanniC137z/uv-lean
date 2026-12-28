import UV.CTPacketHard
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Moving majorants. If the comparison functions converge almost everywhere and preserve their integrals, excess beyond their difference is bounded by twice the limiting majorant. This lets the external transfers approach their limit at an arbitrary rate. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : ℕ → X → ℂ} {f : X → ℂ} {H : ℕ → X → ℝ} {h : X → ℝ}

theorem moving_majorant (hF : ∀ n,AEStronglyMeasurable (F n) μ) (hf : AEStronglyMeasurable f μ)
    (hH : ∀ n,Integrable (H n) μ) (hh : Integrable h μ)
    (hB : ∀ n,∀ᵐ x ∂μ,‖F n x‖ ≤ H n x)
    (hC : ∀ᵐ x ∂μ,Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hD : ∀ᵐ x ∂μ,Tendsto (fun n => H n x) atTop (𝓝 (h x)))
    (hI : ∀ n,(∫ x,H n x ∂μ) = ∫ x,h x ∂μ) :
    Tendsto (fun n => ∫ x,F n x ∂μ) atTop (𝓝 (∫ x,f x ∂μ)) := by
  have hb : ∀ᵐ x ∂μ,‖f x‖ ≤ h x := by
    filter_upwards [ae_all_iff.mpr hB,hC,hD] with x h₁ h₂ h₃
    exact le_of_tendsto_of_tendsto h₂.norm h₃ (Eventually.of_forall h₁)
  have iF (n) := (hH n).mono' (hF n) (hB n)
  have jf := hh.mono' hf hb
  let U (n : ℕ) (x : X) := max (‖F n x-f x‖-(H n x-h x)) 0
  have im (n) : Integrable (U n) μ :=
    (((iF n).sub jf).norm.sub ((hH n).sub hh)).sup (show Integrable (fun _ : X => (0:ℝ)) μ by simp)
  have ht : Tendsto (fun n => ∫ x,U n x ∂μ) atTop (𝓝 0) := by
    rw [←integral_zero X ℝ (μ:=μ)]
    refine tendsto_integral_of_dominated_convergence (fun x => 2*h x)
      (fun n => (im n).1) (hh.const_mul _) ?_ ?_
    · intro n
      filter_upwards [hB n,hb] with x hx hy
      unfold U
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [norm_sub_le (F n x) (f x)]) (by linarith [norm_nonneg (f x)])
    filter_upwards [hC,hD] with x hx hy
    have lim := (((hx.sub_const (f x)).norm.sub (hy.sub_const (h x))).max
      (tendsto_const_nhds (x:=(0:ℝ))))
    simpa only [sub_self,norm_zero,max_self] using lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro n
  rw [←integral_sub (iF n) jf]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle : (∫ x, ‖F n x-f x‖ ∂μ) ≤ ∫ x,U n x+(H n x-h x) ∂μ :=
    integral_mono ((iF n).sub jf).norm ((im n).add ((hH n).sub hh))
      (fun x => sub_le_iff_le_add.mp (le_max_left _ _))
  have ih : Integrable (fun x => H n x-h x) μ := (hH n).sub hh
  rwa [integral_add (im n) ih,integral_sub (hH n) hh,hI,sub_self,add_zero] at hle

end UV.BoxLimit