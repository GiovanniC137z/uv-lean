import UV.ParityAnalyticRigidity

/-! Subtracted spectral identity for the actual trace logarithm.
Only differences are used. The proof assigns no finite value to the
unsubtracted vacuum integral. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {n : ℕ} (G : Covariance n) {a : ℝ} (ha : 0<a) (hg : Holomorphic G)

def remainder (a : ℝ) (z : ℂ) := paritySymbol G z-transform G.phase a z/2

include ha in
theorem remainder_cont {x : ℝ} (hx : 0<x) : ContinuousAt (remainder G a) (x:ℂ) := by
  obtain ⟨_,hc⟩ := guard_real ha
  obtain ⟨_,hd⟩ := guard_real hx
  exact (axis_cont G hx).sub
    ((transform_deriv G.measurable G.bound hc hd).continuousAt.div_const 2)

include ha hg

theorem symbol_constant : ∀ z : ℂ,0<z.im → remainder G a z=paritySymbol G a := by
  obtain ⟨_,hc⟩ := guard_real ha
  have hf : UpperAnalytic (remainder G a) := by
    intro z hz
    obtain ⟨_,hd⟩ := guard_upper hz
    exact (symbol_diff G hg hz).sub
      ((transform_deriv G.measurable G.bound hc hd).differentiableAt.div_const 2)
  have hr (z : ℂ) (hz : 0<z.im) : (remainder G a z).im=0 := by
    rw [remainder,sub_im,Complex.div_ofNat_im,physical_im G hg ha hz]
    ring
  obtain ⟨c,hc'⟩ := upper_rigid hf hr
  have he := vertical_value (remainder_cont G ha ha) hc'
  simp [remainder,transform,resolvent] at he
  exact fun z hz => (hc' z hz).trans he.symm

theorem dispersion_upper {z : ℂ} (hz : 0<z.im) :
    paritySymbol G z-paritySymbol G a=transform G.phase a z/2 := by
  have h := symbol_constant G ha hg z hz
  unfold remainder at h
  linear_combination h

theorem dispersion_axis {x : ℝ} (hx : 0<x) :
    paritySymbol G x-paritySymbol G a=transform G.phase a x/2 := by
  have h := vertical_value (remainder_cont G ha hx) (symbol_constant G ha hg)
  unfold remainder at h
  linear_combination h

end UV.ParityFinish
