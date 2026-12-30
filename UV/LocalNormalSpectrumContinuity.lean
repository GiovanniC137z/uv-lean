import UV.LocalNormalSpectrumSpatial

/-! Continuous equal-time packet in the exact spatial momentum Hilbert space. The same spectral measure also controls the time dependence of the measured covariance. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 160000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

theorem mass_cont (H : Packet h) (m : 0 < M) :
    Continuous (fun z : ℝ × S => massive M h z.1 z.2) := by
  have a : Continuous (fun z : ℝ × S => (massive M h z.1 z.2:ℂ)) := by
    simp_rw [mass_shell H m]
    refine continuous_of_dominated (bound:=density M h) (fun z => ?_)
      (fun z => .of_forall fun k => ?_) (density_int m H) (.of_forall fun k => ?_)
    · have c := H.hat_cont
      apply Measurable.aestronglyMeasurable
      unfold osc phase propagator density dispersion
      fun_prop
    · rw [norm_mul,osc_norm,one_mul,Complex.norm_real,propagator,
        Real.norm_of_nonneg (mul_nonneg (density_nn _ _ _) (exp_pos _).le)]
      exact mul_le_of_le_one_right (density_nn _ _ _) (time_cost m _ _)
    unfold osc phase propagator
    fun_prop
  simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.comp a

theorem state_cont (H : Packet h) (m : 0 < M) : Continuous (state H m) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have f : Continuous (fun x => ‖state H m x-state H m c‖ ^ 2) := by
    have h' (x y : S) : ‖state H m x-state H m y‖^2 =
        massive M h 0 0 - 2*massive M h 0 (x-y)+massive M h 0 0 := by
      have u (z : S) : ‖state H m z‖^2 = massive M h 0 0 := by
        rw [norm_sq_eq_re_inner (𝕜:=ℂ),equal_time,sub_self]; rfl
      rw [norm_sub_sq (𝕜:=ℂ),u,u,equal_time]; rfl
    simp_rw [h']
    have a : Continuous (fun x => massive M h 0 (x-c)) := by
      simpa only [Function.comp_def] using (mass_cont H m).comp (show Continuous (fun x : S => ((0:ℝ),x-c)) by fun_prop)
    exact (continuous_const.sub (continuous_const.mul a)).add continuous_const
  have b : Continuous (fun x => ‖state H m x-state H m c‖) := by simpa using f.sqrt
  simpa using b.tendsto c

end UV.LocalNormal.Spectrum
