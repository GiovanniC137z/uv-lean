import UV.AngularRim

/-! Differentiation off the real angular segment, and choice of the square-root
value on each imaginary ray by the branch asymptotic to z. -/
noncomputable section
namespace UV.SectorPlane.AngularRim
open MeasureTheory Real Set Filter UV.Carrier
open scoped Topology

theorem resolvent_derivative {z : ℂ} (hz : 0 < |z.im|) :
    HasDerivAt resolvent (-(∫ u in Ioo (-1:ℝ) 1, moment 2 z u)) z := by
  let δ := |z.im|/2
  have hδ : 0 < δ := half_pos hz
  have hgap (w : ℂ) (hw : w ∈ Metric.ball z δ) : δ ≤ |w.im| := by
    rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev] at hw
    have hd := (Complex.abs_im_le_norm (z-w)).trans_lt hw
    rw [Complex.sub_im] at hd
    have ha := abs_sub_abs_le_abs_sub z.im w.im
    unfold δ at *
    linarith
  let F := fun z' => moment 1 z'
  let G := fun z' u => -(moment 2 z' u)
  have hf : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w)
      (volume.restrict (Ioo (-1:ℝ) 1)) := by
    exact .of_forall fun _ => by unfold F moment coneInvariantDensity; fun_prop
  have hg : AEStronglyMeasurable (G z) (volume.restrict (Ioo (-1:ℝ) 1)) := by
    unfold G moment coneInvariantDensity; fun_prop
  have b (u : ℝ) (w : ℂ) (hw : w ∈ Metric.ball z δ) :
      ‖G w u‖ ≤ ‖coneInvariantDensity u‖ * δ⁻¹^2 := by
    rw [show G w u = -moment 2 w u by rfl,norm_neg]
    exact bound _ hδ (hgap w hw) u
  have he (u : ℝ) (w : ℂ) (hw : w ∈ Metric.ball z δ) :
      HasDerivAt (fun z' => F z' u) (G w u) w := by
    have hne : (u:ℂ)+w ≠ 0 := by
      intro ha
      have hi := congrArg Complex.im ha
      simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.zero_im] at hi
      exact (abs_pos.mp (hδ.trans_le (hgap w hw))) hi
    have h := ((((hasDerivAt_id' w).const_add (u:ℂ)).inv hne).const_mul
      (coneInvariantDensity u : ℂ))
    simpa [F,G,moment,Complex.real_smul,div_eq_mul_inv] using h
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hδ hf (integrable 1 hz)
    hg (.of_forall b) (density_integrable.norm.mul_const (δ⁻¹^2)) (.of_forall he)).2
  unfold G at hd
  rw [integral_neg] at hd
  exact hd

theorem negative_derivative {η t : ℝ} (ht : 0 < t) (hη : η^2 = 1) :
    HasDerivAt resolvent (-coefficient η t) (side η t) := by
  rw [←(square ht hη).2]
  exact resolvent_derivative (by rw [side_im ht hη]; exact ht)

def axisRoot (η t : ℝ) := side η (√(1+t^2))

theorem side_sq {η : ℝ} (hη : η^2 = 1) (t : ℝ) :
    side η t ^ 2 = -(t:ℂ)^2 := by
  rw [side,mul_pow,Complex.I_sq,←Complex.ofReal_pow,mul_pow,hη,one_mul,
    neg_one_mul,Complex.ofReal_pow]

theorem root_sq {η : ℝ} (hη : η^2 = 1) (t : ℝ) :
    axisRoot η t ^ 2 = side η t ^ 2 - 1 := by
  rw [axisRoot,side_sq hη,side_sq hη,←Complex.ofReal_pow,
    Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem branch_at_infinity {η : ℝ} (hη : η^2 = 1) :
    Tendsto (fun t : ℝ => axisRoot η t / side η t) atTop (𝓝 1) := by
  have hn : η ≠ 0 := by intro h; simp [h] at hη
  have ht : Tendsto (fun t : ℝ => 1 + 1/t^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))))
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht.sqrt)
  rw [Real.sqrt_one,Complex.ofReal_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t htp
  have he : √(1+1/t^2) = √(1+t^2)/t := by
    rw [show 1+1/t^2 = (1+t^2)/t^2 by field_simp; ring, Real.sqrt_div (by positivity),
      Real.sqrt_sq htp.le]
  change (√(1+1/t^2):ℝ) = axisRoot η t / side η t
  rw [he,axisRoot,side,side]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hn,Complex.ofReal_ne_zero.mpr htp.ne']

theorem simple_branch {η t : ℝ} (ht : 0 < t) (hη : η^2 = 1) :
    resolvent (side η t) = (1 + side η t) / axisRoot η t - 1 := by
  have hn : η ≠ 0 := by intro h; simp [h] at hη
  have hη' : (η:ℂ)^2 = 1 := by exact_mod_cast hη
  rw [simple ht hη,axisRoot,side,side]
  push_cast
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hn,Complex.ofReal_ne_zero.mpr (show (√(1+t^2):ℝ) ≠ 0 by positivity)]
  linear_combination -(η:ℂ)^2 * Complex.I_sq + hη'

end UV.SectorPlane.AngularRim
