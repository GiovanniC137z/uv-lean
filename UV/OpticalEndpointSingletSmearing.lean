import UV.OpticalEndpointSingletTests

/-! External singlet probes are integrated before or after other lines with the same estimate. Bessel's inequality controls the full reciprocal sum. -/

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
open UV.FixedShell
variable {μ : ℝ} {f : ℝ→Space}

theorem test_sum (h : 0<μ) (b : Bool) (f : ℝ→Space) (r t : ℝ) :
    (∫⁻ z,‖M.spatialTest μ b f r t z‖ₑ^2 ∂photonLaw)≤
      ENNReal.ofReal (‖f (M.clip t)‖^2*(π/μ)) := by
  have a : (∫⁻ ν,ENNReal.ofReal (oppositeShellKernel μ ν))=ENNReal.ofReal (π/μ) := by
    rw [←ofReal_integral_eq_lintegral_ofReal (opposite_shell_kernel_integrable h)
      (ae_of_all _ fun ν=>by dsimp [oppositeShellKernel]; positivity),opposite_shell_kernel_mass h]
  let v:=sampled (f (M.clip t))
  refine (lintegral_mono (M.test_site h b f r t)).trans ((lintegral_prod_le _).trans ?_)
  change (∫⁻ k,∫⁻ ν,ENNReal.ofReal (‖v.val k‖^2)*
    ENNReal.ofReal (oppositeShellKernel μ ν) ∂volume ∂Measure.count)≤_
  rw [lintegral_count]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,a,ENNReal.tsum_mul_right]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) v.square,
    ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (sampled_cost _)) le_rfl

theorem test_packet (h : 0<μ) (b : Bool) (hf : Continuous f) :
    ∃ (C : ℝ) (U : MovingPacket),0<C ∧ ∀ r t z,
      (C:ℂ)*U.value r t z=M.spatialTest μ b f r t z := by
  obtain ⟨B,g⟩:=(isCompact_Icc : IsCompact (Icc (0:ℝ) M.T)).exists_bound_of_continuousOn hf.continuousOn
  let D:=sqrt (1+B^2*(π/μ))
  have d : 0<D:=by unfold D; positivity
  have a : ∀ r∈Ioc (0:ℝ) 1, ∀ t,
      (∫⁻ z,‖M.spatialTest μ b f r t z‖ₑ^2 ∂photonLaw)≤ENNReal.ofReal (D^2) := by
    intro r _ t
    refine (M.test_sum h b f r t).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show D^2=1+B^2*(π/μ) from sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (g _ (M.clip_in t)) 2) (by positivity : 0≤π/μ)).trans
        (le_add_of_nonneg_left zero_le_one)
  exact ⟨D,MovingPacket.rescale _ (M.test_m μ b hf) (M.test_c μ b hf) d a,d,
    MovingPacket.restore _ _ _ _ _⟩

end Model

end UV.OpticalMoment
