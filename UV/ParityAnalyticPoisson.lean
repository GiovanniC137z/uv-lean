import UV.ParityAnalyticFatou
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Pass from positive slices to the actual boundary representative.
The affine variable substitution transports its exceptional set to
a null set for every fixed interior point. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
variable {F : ℂ → ℂ} {C : ℝ} (hf : UpperAnalytic F) (hb : InStrip F C)

theorem affine_ae {P : ℝ → Prop} (h : ∀ᵐ t,P t) (x : ℝ) {y : ℝ} (hy : y≠0) :
    ∀ᵐ t,P (x+y*t) :=
  (quasiMeasurePreserving_smul volume hy).ae
    ((measurePreserving_add_left volume x).quasiMeasurePreserving.ae h)

include hf in
theorem height_cont (x : ℝ) {y : ℝ} (hy : 0<y) : ContinuousAt (AtHeight F x) y := by
  apply Complex.continuous_im.continuousAt.comp
  apply (hf ((x:ℂ)+(y:ℂ)*I) (by simpa using hy)).continuousAt.comp (f:=fun v : ℝ => (x:ℂ)+v*I)
  fun_prop

include hf hb in
theorem poisson {b : ℝ → ℝ}
    (h : ∀ᵐ t,Tendsto (AtHeight F t) (𝓝[>] 0) (𝓝 (b t))) (x : ℝ) {y : ℝ} (hy : 0<y) :
    (∫ t,cauchy t*b (x+y*t))=Real.pi*AtHeight F x y := by
  let M := fun a t => cauchy t*AtHeight F (x+y*t) a
  have ht : Tendsto (fun a => ∫ t,M a t) (𝓝[>] 0) (𝓝 (∫ t,cauchy t*b (x+y*t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => cauchy t*C)
      ?_ ?_ (cauchy_int.mul_const C) ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (cauchy_cont.mul ((horizontal_cont hf ha).comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact .of_forall fun t => cauchy_mul (horizontal_bound hb ha _) t
    exact (affine_ae h x hy.ne').mono fun _ hl => tendsto_const_nhds.mul hl
  have hh : Tendsto (fun a => y+a) (𝓝[>] (0:ℝ)) (𝓝 y) := by
    have h0 : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h0.const_add y
  refine tendsto_nhds_unique ht ((((height_cont hf x hy).tendsto.comp hh).const_mul
    Real.pi).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (line_poisson hf hb x hy ha).symm

end UV.ParityFinish
