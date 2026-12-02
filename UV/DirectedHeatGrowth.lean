import UV.StableDirectedBoundary

/-! The literal transported heat exponential and its exact timelike norm. -/

noncomputable section
open Filter Complex
open scoped Topology ComplexConjugate

namespace UV

theorem heat_exponential_directed_transport (t : ℝ) (z : ℂ) :
    Carrier.carrierFunction (fun w => Complex.exp ((t : ℂ) * w))
      (Carrier.directedEmbedding z) =
        Carrier.directedEmbedding (Complex.exp ((t : ℂ) * z)) := by
  apply Carrier.carrierFunction_directed
  simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal]

theorem directedEmbedding_norm (z : ℂ) : ‖Carrier.directedEmbedding z‖ = ‖z‖ := by
  simp [Carrier.directedEmbedding, Prod.norm_def]

theorem heat_exponential_timelike_norm (t s η ε : ℝ) :
    ‖Complex.exp ((t : ℂ) * ((s : ℂ) + (η * ε : ℝ) * I))‖ = Real.exp (t * s) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

theorem directed_heat_timelike_norm (t s η ε : ℝ) :
    ‖Carrier.directedEmbedding (Complex.exp ((t : ℂ) * ((s : ℂ) + (η * ε : ℝ) * I)))‖ =
      Real.exp (t * s) := by
  rw [directedEmbedding_norm, heat_exponential_timelike_norm]

theorem heat_exponential_timelike_growth {t : ℝ} (ht : 0 < t) (η ε : ℝ) :
    Tendsto (fun s : ℝ =>
      ‖Complex.exp ((t : ℂ) * ((s : ℂ) + (η * ε : ℝ) * I))‖) atTop atTop := by
  simp_rw [heat_exponential_timelike_norm]
  exact Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos ht).mpr tendsto_id)

theorem directed_heat_timelike_growth {t : ℝ} (ht : 0 < t) (η ε : ℝ) :
    Tendsto (fun s : ℝ =>
      ‖Carrier.directedEmbedding (Complex.exp ((t : ℂ) * ((s : ℂ) + (η * ε : ℝ) * I)))‖)
      atTop atTop := by
  simp_rw [directedEmbedding_norm]
  exact heat_exponential_timelike_growth ht η ε

end UV
