import UV.PairPlaneWave

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

/-- Order-zero Bessel function in the real angular convention. -/
def J0 (r : ℝ) := (2*π)⁻¹ * ∫ θ in Ioc 0 (2*π), cos (r*cos θ)
def direction (θ : ℝ) : SectorPlane.UnitVector P :=
  ⟨!₂[cos θ,sin θ],by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs,sq_abs,cos_sq_add_sin_sq]⟩

theorem direction_cont : Continuous (fun θ => (direction θ).val) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f:=fun θ => ![cos θ,sin θ]) ?_
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_cos
  exact continuous_sin

theorem directional_J0 (r : ℝ) (z : P) :
    (2*π)⁻¹ * (∫ θ in Ioc 0 (2*π), cos ⟪r • (direction θ).val,z⟫) = J0 (‖z‖*r) := by
  let w : ℂ := ⟨z 0,z 1⟩
  have hn : ‖w‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.normSq_apply,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [w,sq]
  let f := fun θ => cos (‖z‖*r*cos θ)
  have h (θ) : cos ⟪r • (direction θ).val,z⟫ = f (θ-w.arg) := by
    unfold f
    congr 1
    rw [real_inner_smul_left,PiLp.inner_apply,Fin.sum_univ_two,cos_sub,← hn]
    change r * (z 0*cos θ+z 1*sin θ) = _
    have h0 : ‖w‖*cos w.arg = z 0 := Complex.norm_mul_cos_arg w
    have h1 : ‖w‖*sin w.arg = z 1 := Complex.norm_mul_sin_arg w
    rw [← h0,← h1]
    ring
  have hp : Function.Periodic f (2*π) := fun θ => by simp [f]
  have hi := hp.intervalIntegral_add_eq (-w.arg) 0
  rw [zero_add,add_comm (-w.arg),←sub_eq_add_neg] at hi
  unfold J0
  simp_rw [h]
  rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π),
    intervalIntegral.integral_comp_sub_right,show (0:ℝ)-w.arg= -w.arg by simp,hi,
    intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]

theorem J0_pair (d : ℕ) (L : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ p, J0 (sep L p*√v) ∂pair d) = b d L v := by
  let f (p : Y d × Y d) (θ : ℝ) := cos ⟪√v • (direction θ).val,diff L p⟫
  have hi : Integrable (Function.uncurry f) ((pair d).prod (volume.restrict (Ioc 0 (2*π)))) := by
    apply (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable
      (Real.continuous_cos.comp (Continuous.inner
        (continuous_const.smul (direction_cont.comp continuous_snd))
        ((diff_cont d L).comp continuous_fst))))
    exact ae_of_all _ (fun _ => abs_cos_le_one _)
  unfold sep
  simp_rw [← directional_J0]
  rw [integral_const_mul,integral_integral_swap hi]
  unfold f
  simp_rw [cosine_pair,norm_smul,(direction _).property,mul_one,Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt hv]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity)]
  field_simp

end UV.PairPlane
