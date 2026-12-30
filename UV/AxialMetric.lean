import UV.ExpandedNormalWordOneInterval
import UV.RadialSourceAC

/-! The inverse coordinate proves the chain rule for a real component of any mode at every point of the open collar. Totalized derivatives agree even at exceptional points. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

def density (b : ℝ) (v : ℝ → ℝ) (z : ℝ) := (deriv v z)^2 + b^2*(v z)^2
def action (b : ℝ) (v : ℝ → ℝ) := ∫⁻ z in Ioi 0, ENNReal.ofReal (density b v z)

def original (b : ℝ) (w : ℝ → ℝ) :=
  ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal (r^4*(deriv w r)^2+b^2/r^4*(w r)^2)

theorem depth_chain (v : ℝ → ℝ) (hr : r∈Ioo (0:ℝ) 1) :
    deriv (v ∘ collarDepth) r = deriv v (collarDepth r)*(-(r^4)⁻¹) := by
  by_cases h : DifferentiableAt ℝ v (collarDepth r)
  · exact (h.hasDerivAt.comp r (collarDepth_hasDerivAt hr.1)).deriv
  have hz := collarDepth_in_positive_halfline hr
  have h' : ¬ DifferentiableAt ℝ (v ∘ collarDepth) r := by
    intro hf
    rw [←collarRadius_depth hr.1] at hf
    apply h
    apply (hf.comp (collarDepth r) (collar_radius_hasDerivAt hz).differentiableAt).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with z h0
    simp only [Function.comp_apply,collarDepth_radius (show 0≤z from h0.le)]
  rw [deriv_zero_of_not_differentiableAt h',deriv_zero_of_not_differentiableAt h,zero_mul]

theorem coordinate (b : ℝ) (v : ℝ → ℝ) : original b (v ∘ collarDepth) = action b v := by
  have he := radial_change_arbitrary_power 8 (fun z => ENNReal.ofReal (density b v z))
  simp only [depthVertexWeight,sub_self,zero_div,rpow_zero,ENNReal.ofReal_one,one_mul] at he
  rw [original,action,←he]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 := hr.1
  rw [depth_chain _ hr,Function.comp_apply,show (4:ℝ)-8= -(↑(4:ℕ):ℝ) by norm_num,
    rpow_neg hr0.le,rpow_natCast,←ENNReal.ofReal_mul (by positivity),density]
  congr 1
  field_simp

theorem outer_data (v : ℝ → ℝ) : (v ∘ collarDepth) 1=v 0 := by
  simp [collarDepth]

end UV.HolonomyBoundary
