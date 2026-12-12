import UV.TransverseShellSlice
noncomputable section
namespace UV.ShellTailTest
open MeasureTheory Set Metric Real Filter
open scoped Topology
variable {n : ℕ} {φ : ℝ → ℝ}

abbrev Rest (n : ℕ) := EuclideanSpace ℝ (Fin n)

def split (n : ℕ) : BallSpace n ≃ᵐ ℝ × Rest n :=
  ((EuclideanSpace.measurableEquiv (Fin (n+1))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (EuclideanSpace.measurableEquiv (Fin n)).symm)

theorem split_preserving (n : ℕ) : MeasurePreserving (split n) volume (volume.prod volume) :=
  ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
    ((EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).symm _)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin (n+1))))

theorem split_norm (x : BallSpace n) :
    ‖x‖^2 = ((split n x).1)^2 + ‖(split n x).2‖^2 := by
  have he (j : Fin n) : (split n x).2 j = x j.succ := by
    change x ((0 : Fin (n+1)).succAbove j) = _
    simp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq]
  simp only [he,Real.norm_eq_abs,sq_abs]
  rfl

def disk (n : ℕ) := closedBall (0:Rest n) 1
def radius (y : Rest n) := √(1-‖y‖^2)

theorem slice_mem (u : ℝ) (y : Rest n) :
    (split n).symm (u,y) ∈ disk (n+1) ↔
      y ∈ disk n ∧ u ∈ Icc (-(radius y)) (radius y) := by
  have he := split_norm ((split n).symm (u,y))
  rw [MeasurableEquiv.apply_symm_apply] at he
  simp only [disk,mem_closedBall_zero_iff,mem_Icc,radius] at *
  have hn := norm_nonneg ((split n).symm (u,y))
  have hn' := norm_nonneg y
  constructor
  · intro h
    have h1 : ‖y‖ ≤ 1 := by nlinarith [sq_nonneg u]
    have h2 := Real.sq_sqrt (show 0 ≤ 1-‖y‖^2 by nlinarith)
    have h3 := sqrt_nonneg (1-‖y‖^2)
    exact ⟨h1,by nlinarith,by nlinarith⟩
  rintro ⟨h1,h2,h3⟩
  nlinarith [Real.sq_sqrt (show 0 ≤ 1-‖y‖^2 by nlinarith)]

theorem slices {f : BallSpace n → ℝ} (hf : Continuous f) :
    (∫ x in disk (n+1), f x) =
      ∫ y in disk n, ∫ u in -(radius y)..radius y, f ((split n).symm (u,y)) := by
  have hi : IntegrableOn f (disk (n+1)) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hs : MeasurableSet (disk (n+1)) := measurableSet_closedBall
  have hp := (split_preserving n).symm (split n)
  have hg := hp.integrable_comp_of_integrable (hi.integrable_indicator hs)
  simp only [Function.comp_def] at hg
  rw [← integral_indicator hs,← hp.integral_comp',integral_prod_symm _ hg,
    ← integral_indicator (show MeasurableSet (disk n) from measurableSet_closedBall)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ disk n
  · have hr : 0 ≤ radius y := sqrt_nonneg _
    rw [indicator_of_mem hy,intervalIntegral.integral_of_le (neg_le_self hr),
      ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with u
    simp [indicator,slice_mem,hy]
  simp [indicator,slice_mem,hy]

end UV.ShellTailTest
