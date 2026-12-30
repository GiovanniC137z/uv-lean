import UV.FermiAnglePartition

/-! The critical angle response includes the normalization of the
boundary law. The Hessian in the first expectation is the actual
second derivative of the lattice determinant logarithm. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.Length

def normalized (h c m θ : ℝ) := partition h c m 1 θ / partition h c m 0 θ

theorem boundary_weight (h c m θ : ℝ) :
    normalized h c m θ =
      ∫ l in Ioi (0:ℝ), exp (logTrace h l m θ) *
        (law h c m 0 θ l / partition h c m 0 θ) := by
  simp_rw [←mul_div_assoc,integral_div]
  unfold normalized
  congr 1
  unfold partition
  refine integral_congr_ae (.of_forall (fun l => ?_))
  unfold law logWeight
  simp only [one_mul,zero_mul,add_zero,exp_add]
  ring

private theorem log_stationary {F : ℝ → ℝ} {a : ℝ}
    (hp : ∀ x, 0 < F x) (hd : ∀ x, DifferentiableAt ℝ F x) (hz : deriv F 0 = 0)
    (he : HasDerivAt (deriv F) a 0) :
    HasDerivAt (deriv (fun x => log (F x))) (a / F 0) 0 := by
  have e : deriv (fun x => log (F x)) = fun x => deriv F x / F x :=
    funext (fun x => ((hd x).hasDerivAt.log (hp x).ne').deriv)
  rw [e]
  convert he.div (hd 0).hasDerivAt (hp 0).ne' using 1
  rw [hz]
  have h0 := (hp 0).ne'
  field_simp
  ring

theorem log_partition {h c m d : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 < m)
    (hd : d ∈ Icc (0:ℝ) 1) :
    HasDerivAt (deriv (fun x => log (partition h c m d x)))
      (moment h c m d (fun l => d * deriv (deriv (logTrace h l m)) 0) -
        c4 h * moment h c m d (fun l => (l^4)⁻¹)) 0 := by
  have u := part_derivatives hh hc hm hd
  have hz : deriv (partition h c m d) 0 = 0 := by
    rw [(u 0).1.deriv]
    simp [first,score,angular_zero]
  have hs := log_stationary (part_positive hh hc hm hd.2)
    (fun x => (u x).1.differentiableAt) hz (u 0).2.1
  have eq : ∫ l in Ioi (0:ℝ), second h c m d 0 l =
      ∫ l in Ioi (0:ℝ), weightedHessian h c m d l +
          (-c4 h) * (law h c m d 0 l*(l^4)⁻¹) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with l hl using
      split_second hh hl hm c d
  rw [eq,integral_add (hessian_integrable hh hc hm hd)
    ((inverse_fourth hh hc hm hd.2).const_mul _),integral_const_mul] at hs
  convert hs using 1
  unfold moment weightedHessian
  ring

theorem wilson_response {h c m : ℝ} (hh : 0 < h) (hc : 0 < c) (hm : 0 < m) :
    HasDerivAt (deriv (fun θ => log (normalized h c m θ)))
      (moment h c m 1 (fun l => deriv (deriv (logTrace h l m)) 0) +
        c4 h * (moment h c m 0 (fun l => (l^4)⁻¹) - moment h c m 1 (fun l => (l^4)⁻¹))) 0 := by
  have e : deriv (fun θ => log (normalized h c m θ)) =
      fun θ => deriv (fun x => log (partition h c m 1 x)) θ -
        deriv (fun x => log (partition h c m 0 x)) θ := by
    have i : (fun θ => log (normalized h c m θ)) = fun θ =>
        log (partition h c m 1 θ) - log (partition h c m 0 θ) := by
      exact funext fun θ => log_div (part_positive hh hc hm le_rfl θ).ne'
        (part_positive hh hc hm zero_le_one θ).ne'
    rw [i]
    funext θ
    have d (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :=
      ((part_derivatives hh hc hm hr θ).1.log (part_positive hh hc hm hr.2 θ).ne').differentiableAt
    exact deriv_sub (d 1 ⟨zero_le_one,le_rfl⟩) (d 0 ⟨le_rfl,zero_le_one⟩)
  rw [e]
  convert (log_partition hh hc hm (right_mem_Icc.mpr zero_le_one)).sub
    (log_partition hh hc hm (left_mem_Icc.mpr zero_le_one)) using 1
  simp only [moment,one_mul,zero_mul,mul_zero,integral_zero,zero_div]
  ring

end UV.Length
