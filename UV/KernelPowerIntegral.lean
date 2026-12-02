import UV.LaplaceMellinMoments
import UV.HeatMeasure
import UV.MomentRecurrence
import UV.GeneralQED

/-! Exact real-power integrals of the actual normalized massive square-root
kernel and the sharp bare Ward coefficient bound. The evaluation follows
from the actual representing measure and the first inverse moment. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

namespace UV

theorem kernel_rpow_eq_depth_mul (a M u p : ℝ) :
    (kernel a M u) ^ p = kernel (p * a) M u := by
  unfold kernel
  rw [← Real.exp_mul]
  congr 1
  ring

theorem oqed_kernel_lintegral {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (kernel a M u)) =
      ENNReal.ofReal (2 / a ^ 2 + 2 * M / a) := by
  have hneg : oqedHeatMeasure a M (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (oqedHeatMeasure_nonnegative_support ha M)
  have hp (u : ℝ) (hu : 0 < u) :
      positiveLaplace (oqedHeatMeasure a M) u = ENNReal.ofReal (kernel a M u) := by
    rw [positiveLaplace_eq_ofReal_laplace _ hneg (oqedHeatMeasure_no_atom_zero ha M) hu.le,
      oqedHeatMeasure_laplace ha.le hu.le]
  have hm := laplace_mellin_inverseMoment (oqedHeatMeasure a M) (β := 1) zero_lt_one
  simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, Gamma_one, one_mul] at hm
  have he : (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal (kernel a M u)) =
      inverseMoment (oqedHeatMeasure a M) 1 := by
    rw [← hm]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact (hp u hu).symm
  rw [he, oqedHeatMeasure_inverseMoment ha,
    oqedInverseMoment_one (mul_nonneg ha.le hM)]
  simp only [mul_one]
  rw [Real.rpow_neg ha.le, Real.rpow_two]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a))]
  congr 1
  field_simp

/-- The extended-valued version of `eq:OQED-kernel-Lp`, valid for every real
positive p and with mass parameter M=0 included. -/
theorem oqed_kernel_rpow_lintegral {a M p : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hp : 0 < p) :
    (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal ((kernel a M u) ^ p)) =
      ENNReal.ofReal (2 / (p ^ 2 * a ^ 2) + 2 * M / (p * a)) := by
  simp_rw [kernel_rpow_eq_depth_mul]
  rw [oqed_kernel_lintegral (mul_pos hp ha) hM, mul_pow]

theorem oqed_kernel_rpow_integrable {a M p : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hp : 0 < p) :
    IntegrableOn (fun u : ℝ => (kernel a M u) ^ p) (Ioi 0) := by
  refine ⟨?_, ?_⟩
  · simp_rw [kernel_rpow_eq_depth_mul]
    unfold kernel depthProfile
    fun_prop
  · rw [hasFiniteIntegral_iff_norm]
    have he (u : ℝ) : ‖(kernel a M u) ^ p‖ = (kernel a M u) ^ p :=
      Real.norm_of_nonneg (Real.rpow_nonneg (kernel_pos a M u).le p)
    simp_rw [he]
    rw [oqed_kernel_rpow_lintegral ha hM hp]
    exact ENNReal.ofReal_lt_top

/-- The actual ordinary integral, after integrability has been proved. -/
theorem oqed_kernel_rpow_integral {a M p : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hp : 0 < p) :
    (∫ u : ℝ in Ioi 0, (kernel a M u) ^ p) =
      2 / (p ^ 2 * a ^ 2) + 2 * M / (p * a) := by
  have he := ofReal_integral_eq_lintegral_ofReal (oqed_kernel_rpow_integrable ha hM hp)
    (Eventually.of_forall fun u => Real.rpow_nonneg (kernel_pos a M u).le p)
  rw [oqed_kernel_rpow_lintegral ha hM hp] at he
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (integral_nonneg fun u =>
    Real.rpow_nonneg (kernel_pos a M u).le p), ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hreal

theorem oqed_kernel_square_integrable {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    IntegrableOn (fun u : ℝ => kernel a M u ^ 2) (Ioi 0) := by
  simpa only [Real.rpow_two] using
    oqed_kernel_rpow_integrable (p := 2) ha hM (by norm_num)

theorem oqed_kernel_square_integral {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    (∫ u : ℝ in Ioi 0, kernel a M u ^ 2) = 1 / (2 * a ^ 2) + M / a := by
  have h := oqed_kernel_rpow_integral (p := 2) ha hM (by norm_num)
  simp only [Real.rpow_two] at h
  rw [h]
  field_simp

theorem oqed_qedKappa_massless {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (e : ℝ) :
    qedKappa (kernel a M) 0 e = e ^ 2 / (16 * Real.pi ^ 2 * a ^ 2) * (1 + 2 * a * M) := by
  rw [qedKappa_massless, oqed_kernel_square_integral ha hM]
  field_simp
  ring

theorem oqed_qedKappa_pos {a M e : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (he : e ≠ 0) (m : ℝ) : 0 < qedKappa (kernel a M) m e := by
  apply qedKappa_pos (by unfold kernel depthProfile; fun_prop)
    (oqed_kernel_square_integrable ha hM) _ m he
  exact fun u _ => kernel_pos a M u

theorem oqed_qedKappa_le {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (m e : ℝ) :
    qedKappa (kernel a M) m e ≤
      e ^ 2 / (16 * Real.pi ^ 2 * a ^ 2) * (1 + 2 * a * M) := by
  rw [← oqed_qedKappa_massless ha hM e, qedKappa_massless]
  unfold qedKappa
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_ae
    (qedKappa_density_integrable (by unfold kernel depthProfile; fun_prop)
      (oqed_kernel_square_integrable ha hM) m) (oqed_kernel_square_integrable ha hM)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_le_of_le_one_left (sq_nonneg _) (qedKappa_density_bounds m hu).2

/-- The massive bound is genuinely strict. The pointwise rational loss has
positive integral; equality occurs for the separate massless endpoint. -/
theorem oqed_qedKappa_lt_massive {a M m e : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hm : 0 < m) (he : e ≠ 0) :
    qedKappa (kernel a M) m e <
      e ^ 2 / (16 * Real.pi ^ 2 * a ^ 2) * (1 + 2 * a * M) := by
  let f : ℝ → ℝ := fun u => kernel a M u ^ 2
  let g : ℝ → ℝ := fun u => (u * (u + 2 * m ^ 2) / (u + m ^ 2) ^ 2) * f u
  have hf : IntegrableOn f (Ioi 0) := oqed_kernel_square_integrable ha hM
  have hg : IntegrableOn g (Ioi 0) :=
    qedKappa_density_integrable (by unfold kernel depthProfile; fun_prop) hf m
  have hpos (u : ℝ) (hu : 0 < u) : 0 < f u - g u := by
    have hlt : u * (u + 2 * m ^ 2) / (u + m ^ 2) ^ 2 < 1 := by
      apply (div_lt_one (sq_pos_of_pos (by positivity : 0 < u + m ^ 2))).mpr
      have hm2 := sq_pos_of_pos (sq_pos_of_pos hm)
      nlinarith
    have hfp : 0 < f u := sq_pos_of_pos (kernel_pos a M u)
    dsimp only [g]
    nlinarith [mul_lt_mul_of_pos_right hlt hfp]
  have hn : ∀ᵐ u ∂volume.restrict (Ioi 0), 0 ≤ f u - g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hpos u hu).le
  have hs : Ioi (0 : ℝ) ⊆ Function.support (fun u => f u - g u) :=
    fun u hu => ne_of_gt (hpos u hu)
  have hmass : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) := by simp
  have hi := (integral_pos_iff_support_of_nonneg_ae hn (hf.sub hg)).mpr
    (hmass.trans_le (measure_mono hs))
  rw [integral_sub hf hg] at hi
  rw [← oqed_qedKappa_massless ha hM e, qedKappa_massless]
  unfold qedKappa
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact sub_pos.mp hi

end UV
