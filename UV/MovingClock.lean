import UV.MovingVerdict

/-! Exact inverse-cube clock on the quartic core of any one switching profile. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}


theorem core_clock (hf : Continuous F) (fp : ∀ y : ℝ,0<y→0<F y) (hh : 0<h)
    (he : ∀ y∈Ioc (0:ℝ) h,F y=y^4/h^2) :
    Tendsto (fun r => r^3*profileClock F r) (𝓝[>] (0:ℝ)) (𝓝 (h^2/3)) := by
  let C := profileClock F h - h^2/(3*h^3)
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hg := ((hid.pow 3).mul_const C).add_const (h^2/3)
  norm_num at hg
  apply hg.congr'
  filter_upwards [Ioo_mem_nhdsGT hh] with r hr
  have hr0 := hr.1
  let P := fun y : ℝ => -h^2/(3*y^3)
  have hc : ContinuousOn P (Icc r h) := by
    apply continuousOn_const.div (continuous_const.mul (continuous_id.pow 3)).continuousOn
    intro y hy
    have hy0 := hr0.trans_le hy.1
    dsimp only [id_eq]
    positivity
  have hd : ∀ y∈Ioo r h,HasDerivAt P ((F y)⁻¹) y := by
    intro y hy
    have hy0 := hr0.trans hy.1
    have H := (hasDerivAt_const y (-h^2)).div ((hasDerivAt_pow 3 y).const_mul 3)
      (by positivity)
    rw [he y ⟨hy0,hy.2.le⟩]
    convert H using 1
    norm_num
    field_simp
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2.le hc hd
    (profile_inverse_intervalIntegrable_between F hf fp hr0 hh)
  rw [←profileClock_sub F hf fp hr0 hh] at H
  unfold P at H
  rw [show profileClock F r=_ from sub_eq_iff_eq_add.mp H]
  unfold C
  field_simp
  ring

end UV.MovingCollar
