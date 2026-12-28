import UV.ParityAnalyticRim

/-! The absorptive part is derived from the analytic upper rim. The
reference term is real and the readout has yet to be applied. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {n : ℕ} (G : Covariance n) (hg : Holomorphic G) {a y : ℝ}
include hg

theorem rim_average (ha : 0<a) (hy : 0<y) (S : ℝ) :
    (continuation G.phase a (rim (-S) y)).im= -Real.pi*
      ∫ u in Ioo 0 1,parityFeynman u*G.interior (parityFeynman u*S) (parityFeynman u*y) := by
  obtain ⟨_,hc⟩ := guard_real ha
  obtain ⟨_,hd⟩ := guard_upper (show 0<(rim (-S) y).im by simpa [rim] using hy)
  have hi := panel_int G.measurable G.bound hc hd
  rw [continuation,panel_identity G.measurable G.bound hc hd,←integral_const_mul]
  rw [←Complex.imCLM_apply,←Complex.imCLM.integral_comp_comm hi]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono
    fun _ hu => rim_identity G hg ha hy S hu)

theorem physical_jump (ha : 0<a) :
    ∀ᵐ S ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun y => (continuation G.phase a (rim (-S) y)).im) (𝓝[>] 0)
        (𝓝 (-Real.pi*parityPhaseCut G.phase S)) := by
  filter_upwards [fraction_transfer (phase_ae G hg)] with S hS
  let F := fun y u => parityFeynman u*G.interior (parityFeynman u*S) (parityFeynman u*y)
  have ht : Tendsto (fun y => ∫ u in Ioo 0 1,F y u) (𝓝[>] 0)
      (𝓝 (parityPhaseCut G.phase S)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (n:ℝ))
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨_,hc⟩ := guard_real ha
      obtain ⟨_,hd⟩ := guard_upper (show 0<(rim (-S) y).im by
        simpa [rim] using (show 0<y from hy))
      have hm := (panel_int G.measurable G.bound hc hd).aestronglyMeasurable
      apply ((Complex.continuous_im.comp_aestronglyMeasurable hm).const_mul
        (-Real.pi)⁻¹).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp only [Function.comp_apply,rim_identity G hg ha hy S hu,F]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      obtain ⟨hh,h1⟩ := parity_feynman_bounds hu
      rw [Real.norm_eq_abs]
      simp only [F,abs_mul,abs_of_pos hh]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (G.interior_bound _ (mul_pos hh hy))
    filter_upwards [hS,ae_restrict_mem measurableSet_Ioo] with u hu hh
    exact tendsto_const_nhds.mul (hu.comp (inward (parity_feynman_bounds hh).1))
  refine (tendsto_const_nhds.mul ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (rim_average G hg ha hy S).symm

end UV.ParityFinish
