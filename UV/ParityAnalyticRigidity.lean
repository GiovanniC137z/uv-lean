import UV.ParityAnalyticImaginary
import Mathlib.Analysis.Complex.OpenMapping

/-! An analytic function with a real image on the upper half-plane
is constant there. Continuity fixes this constant at any strictly
positive reference point. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

theorem vertical_approach (z : ℂ) :
    Tendsto (fun t : ℝ => z+t*I) (𝓝[>] 0) (𝓝 z) := by
  have h : ContinuousAt (fun t : ℝ => z+t*I) 0 := by fun_prop
  simpa using (h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))

theorem upper_rigid {F : ℂ → ℂ} (hf : UpperAnalytic F) (hr : ∀ z : ℂ,0<z.im → (F z).im=0) :
    ∃ c : ℂ,∀ z : ℂ,0<z.im → F z=c := by
  let U := {z : ℂ | 0<z.im}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hconv : Convex ℝ U := convex_halfSpace_gt Complex.imLm.isLinear 0
  have hd : DifferentiableOn ℂ F U := fun z hz => (hf z hz).differentiableWithinAt
  rcases (hd.analyticOnNhd hopen).is_constant_or_isOpen hconv.isPreconnected with h|h
  · exact h
  have hi : I∈U := by simp [U]
  have ht := (vertical_approach (F I)).eventually
    ((h U (Subset.refl _) hopen).mem_nhds (mem_image_of_mem F hi))
  obtain ⟨t,⟨z,hz,he⟩,ht'⟩ := (ht.and self_mem_nhdsWithin).exists
  have h0 := hr z hz
  rw [he] at h0
  simp [hr I hi] at h0
  exact False.elim ((ne_of_gt (show 0<t from ht')) h0)

theorem vertical_value {F : ℂ → ℂ} {x : ℝ} {c : ℂ}
    (hf : ContinuousAt F (x:ℂ)) (hc : ∀ z : ℂ,0<z.im → F z=c) : F x=c := by
  refine tendsto_nhds_unique (hf.tendsto.comp (vertical_approach x))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hc ((x:ℂ)+t*I) (by simpa using (show 0<t from ht))).symm

end UV.ParityFinish
