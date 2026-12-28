import UV.PairDiracWalls

/-! Cauchy recovery on the strip, without assuming the two
individual contour terms integrable at infinity. This also covers
bounded open symbols whose values at infinity differ by direction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {f : ℂ → ℂ} (hf : Frame f)
include hf

theorem contour (p R : ℝ) :
    (∫ x in -R..R,boundary f p x)=
      Complex.I*(wall f p (-R)-wall f p R)+
      (2*Complex.I*f p)*(∫ x in -R..R,(((1+(x-p)^2)⁻¹:ℝ):ℂ)) := by
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (dslope f (p:ℂ)) (point (-R) (-1)) (point R 1)
    ((slide hf p).mono (by
      intro z hz
      have h : z.im ∈ uIcc (point (-R) (-1)).im (point R 1).im := hz.2
      rw [point_im,point_im,uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at h
      exact abs_le.mpr h))
  have hd := (slide_cont hf p false).intervalIntegrable (-R) R (μ:=volume)
  have hu := (slide_cont hf p true).intervalIntegrable (-R) R (μ:=volume)
  have hb := ((row_integral p).1.const_mul (2*Complex.I*f p)).intervalIntegrable (a:= -R) (b:=R)
  simp_rw [divide_rim f p]
  rw [intervalIntegral.integral_add (hd.sub hu) hb,intervalIntegral.integral_sub hd hu,
    intervalIntegral.integral_const_mul]
  simp only [point_re,point_im,smul_eq_mul] at hr
  change (∫ x in -R..R,dslope f (p:ℂ) (rim x false)) -
    (∫ x in -R..R,dslope f (p:ℂ) (rim x true)) +
    Complex.I*wall f p R-Complex.I*wall f p (-R)=0 at hr
  linear_combination hr

theorem contour_limit (p : ℝ) :
    Tendsto (fun R => ∫ x in -R..R,boundary f p x) atTop (𝓝 (2*Complex.I*f p*Real.pi)) := by
  have hx : Tendsto (fun r : ℝ => |r|) atTop atTop :=
    tendsto_id.congr' ((eventually_ge_atTop 0).mono fun _ h => (abs_of_nonneg h).symm)
  have h₁ := wall_limit hf p (X:=fun r => -r) (by simp only [abs_neg];exact hx)
  have h₂ := wall_limit hf p (X:=fun r => r) hx
  have h₃ := intervalIntegral_tendsto_integral (row_integral p).1
    (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot) tendsto_id
  rw [(row_integral p).2] at h₃
  simp_rw [contour hf p]
  simpa using ((h₁.sub h₂).const_mul Complex.I).add (h₃.const_mul (2*Complex.I*f p))

theorem contour_value (p : ℝ) (h : Integrable (boundary f p)) :
    (∫ x,boundary f p x)=2*Complex.I*f p*Real.pi :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral h
    (tendsto_neg_atTop_atBot : Tendsto (fun x : ℝ => -x) atTop atBot) tendsto_id) (contour_limit hf p)

end UV.PairPlane.Diagonal
