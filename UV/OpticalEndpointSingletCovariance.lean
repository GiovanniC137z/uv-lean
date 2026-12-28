import UV.OpticalEndpointSingletPacket

/-! The massive singlet keeps its spatial zero mode. The zero-mode carrier integral is exactly π/μ. All remaining sites can be compared to the transverse nonzero-mode sum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
def axialMass (μ : ℝ) (z : Photon) :=
  if z.1=0 then ENNReal.ofReal (oppositeShellKernel μ z.2) else 0

theorem axial_mass {μ : ℝ} (h : 0<μ) :
    (∫⁻ z,axialMass μ z ∂photonLaw)=ENNReal.ofReal (π/μ) := by
  have m : Measurable (axialMass μ) := Measurable.ite
    ((measurableSet_singleton (0:Site)).preimage measurable_fst)
    (((measurable_snd.pow_const (2:ℕ)).add measurable_const).inv.ennreal_ofReal) measurable_const
  rw [photonLaw,lintegral_prod _ m.aemeasurable,lintegral_count,tsum_eq_single 0]
  · simp only [axialMass,if_true]
    rw [←ofReal_integral_eq_lintegral_ofReal (opposite_shell_kernel_integrable h)
      (ae_of_all _ fun y=>by dsimp [oppositeShellKernel]; positivity),opposite_shell_kernel_mass h]
  · intro k hk
    simp [axialMass,hk]

def massive (μ : ℝ) (z : Photon) := (z.2^2+‖M.momentum z.1‖^2+μ^2)⁻¹
def singletAmp (μ r : ℝ) (z : Photon) :=
  M.pulse r*exp (-(M.width r*‖M.momentum z.1‖))*sqrt (M.massive μ z)

theorem massive_pos {μ : ℝ} (h : 0<μ) (z : Photon) : 0<M.massive μ z := by
  unfold massive
  positivity

theorem massive_m (μ : ℝ) : Measurable (M.massive μ) :=
  (((measurable_snd.pow_const (2:ℕ)).add ((M.waveNumber measurable_id).pow_const
    (2:ℕ))).add_const (μ^2)).inv

theorem scalar_entry {μ : ℝ} (h : 0<μ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) (z : Photon) :
    ENNReal.ofReal (M.singletAmp μ r z ^ 2) ≤
      ENNReal.ofReal (M.trans r z ^ 2)+axialMass μ z := by
  have b:=M.pulse_pos hr.1
  by_cases a : z.1=0
  · refine le_add_left ?_
    rw [axialMass,if_pos a]
    apply ENNReal.ofReal_le_ofReal
    rw [singletAmp,mul_pow,sq_sqrt (M.massive_pos h z).le]
    refine (mul_le_of_le_one_left (M.massive_pos h z).le ?_).trans ?_
    · apply pow_le_one₀ (mul_nonneg b.le (exp_nonneg _))
      exact mul_le_one₀ (M.comparison hr).2.2 (exp_nonneg _)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (M.width_nn _) (norm_nonneg _))))
    · exact inv_anti₀ (by positivity : 0<z.2^2+μ^2)
        (add_le_add_right (le_add_of_nonneg_right (sq_nonneg _)) _)
  · refine le_add_right ?_
    apply ENNReal.ofReal_le_ofReal
    rw [singletAmp,trans,mul_pow,mul_pow _ (sqrt _),sq_sqrt (M.massive_pos h z).le,
      sq_sqrt (M.lineT_nn z),lineT,if_neg a]
    exact mul_le_mul_of_nonneg_left (inv_anti₀
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (M.freq_pos a)))
      (le_add_of_nonneg_right (sq_nonneg _))) (sq_nonneg _)

theorem scalar_mass {μ : ℝ} (h : 0<μ) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    (∫⁻ z,ENNReal.ofReal (M.singletAmp μ r z ^ 2) ∂photonLaw)≤ENNReal.ofReal (M.AT+π/μ) := by
  refine (lintegral_mono (M.scalar_entry h hr)).trans ?_
  have m : Measurable (M.trans r) :=
    (measurable_const.mul ((measurable_const.mul (M.waveNumber measurable_id)).neg.exp)).mul
      (continuous_sqrt.measurable.comp (M.lineT_m measurable_id))
  rw [lintegral_add_left (m.pow_const (2:ℕ)).ennreal_ofReal,axial_mass h,
    ENNReal.ofReal_add M.AT_pos.le (by positivity)]
  exact add_le_add (M.transverse r hr) le_rfl

end Model

end UV.OpticalMoment
