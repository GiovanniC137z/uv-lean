import UV.PairDiracStrip
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Uniform control on the two short sides of an expanding
spectral rectangle. The divided difference fills its removable
singularity at the real eigenvalue. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def wall (f : ℂ → ℂ) (p x : ℝ) :=
  ∫ y in (-1:ℝ)..1,dslope f (p:ℂ) (point x y)

theorem band_real (p : ℝ) : band ∈ 𝓝 (p:ℂ) := by
  exact (show Continuous (fun z : ℂ => |z.im|) by fun_prop).continuousAt.eventually
    (ge_mem_nhds (by simp : |(p:ℂ).im|<1))

variable {f : ℂ → ℂ} (hf : Frame f)
include hf

theorem slide (p : ℝ) : DifferentiableOn ℂ (dslope f (p:ℂ)) band :=
  (Complex.differentiableOn_dslope (band_real p)).mpr hf.1

theorem slide_cont (p : ℝ) (s : Bool) : Continuous (fun x => dslope f (p:ℂ) (rim x s)) :=
  (slide hf p).continuousOn.comp_continuous
    (show Continuous (fun x => rim x s) by unfold rim point;fun_prop) (fun x => rim_mem x s)

omit hf in
theorem wall_bound (p : ℝ) {x C : ℝ} (hc : ∀ z∈band,‖f z‖≤C) (hx : 0 < |x-p|) :
    ‖wall f p x‖≤2*C / |x-p| * |1-(-1)| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  have hh : point x y∈band := by
    rw [uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at hy
    rw [band,mem_setOf_eq,point_im]
    exact abs_le.mpr ⟨hy.1.le,hy.2⟩
  have hd : |x-p|≤‖point x y-(p:ℂ)‖ := by
    simpa [point_re] using abs_re_le_norm (point x y-(p:ℂ))
  have hp : point x y≠(p:ℂ) := sub_ne_zero.mp (norm_pos_iff.mp (hx.trans_le hd))
  rw [dslope_of_ne _ hp,slope_def_field,norm_div]
  have h0 : (p:ℂ)∈band := mem_of_mem_nhds (band_real p)
  have h := (norm_sub_le (f (point x y)) (f p)).trans ((add_le_add
    (hc _ hh) (hc _ h0)).trans_eq (two_mul C).symm)
  exact (div_le_div_of_nonneg_right h (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans h) hx hd)

theorem wall_limit (p : ℝ) {X : ℝ → ℝ} (hX : Tendsto (fun r => |X r|) atTop atTop) :
    Tendsto (fun R => wall f p (X R)) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := hf.2
  have he : Tendsto (fun R => |X R-p|) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun R => |X R|+ -|p|) _
      (tendsto_atTop_add_const_right _ (-|p|) hX)
    intro R
    linarith [abs_sub_abs_le_abs_sub (X R) p]
  have hl := (tendsto_const_nhds (x:=2*C) |>.div_atTop he).mul_const |(1:ℝ)-(-1)|
  rw [zero_mul] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [he.eventually (eventually_gt_atTop 0)] with R hR
  exact wall_bound p hc hR

end UV.PairPlane.Diagonal
