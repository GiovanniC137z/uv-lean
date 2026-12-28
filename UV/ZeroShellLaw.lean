import UV.ZeroShellBelow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Independent Born factors with the actual squared wave function on the channel direct sum. This includes arbitrary phases and vanishing channel coefficients. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass
open scoped InnerProductSpace ENNReal
variable {μ : Measure Channels} (χ : State μ) (hχ : ‖χ‖=1)

def waveLaw : Measure Channels := μ.withDensity (fun k => ENNReal.ofReal (‖χ k‖^2))

theorem wave_integral (F : Channels → ℂ) :
    (∫ k,F k ∂waveLaw χ) = ∫ k,((‖χ k‖^2:ℝ):ℂ)*F k ∂μ := by
  rw [waveLaw,integral_withDensity_eq_integral_toReal_smul₀
    (Lp.memLp χ).norm.integrable_sq.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _),←Complex.coe_smul,smul_eq_mul]

theorem complex_pair (x y : ℂ) : ⟪x,y*x⟫_ℂ = ((‖x‖^2:ℝ):ℂ)*y := by
  rw [←smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [mul_comm]

include hχ in
theorem wave_unit : IsProbabilityMeasure (waveLaw χ) := by
  have he : (∫ k,‖χ k‖^2 ∂μ)=1 := by
    have h := norm_sq_eq_re_inner (𝕜:=ℂ) χ
    rw [hχ,one_pow,L2.inner_def,←integral_re (L2.integrable_inner χ χ)] at h
    refine Eq.trans (integral_congr_ae ?_) h.symm
    filter_upwards with k
    exact norm_sq_eq_re_inner (𝕜:=ℂ) (χ k)
  constructor
  rw [waveLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (Lp.memLp χ).norm.integrable_sq
      (ae_of_all _ fun k => sq_nonneg _),he,ENNReal.ofReal_one]

variable (J : RestChart) {m ζ : ℝ} (hm : 0<m) (hz : ζ<4*m^2)

theorem response_integral :
    ((below μ J hm hz).response χ (le_refl (0:ℝ)):ℂ) =
      ∫ k,freeFactor J m ζ k ∂waveLaw χ := by
  rw [Massive.response_real,L2.inner_def,wave_integral]
  apply integral_congr_ae
  filter_upwards [below_eval μ J hm hz χ] with k h
  change ⟪χ k,(below μ J hm hz).base χ k⟫_ℂ = _
  rw [h,complex_pair]

include hχ in
theorem born_response (N : ℕ) :
    let Q := Measure.pi (fun _ : Fin N => waveLaw χ)
    Integrable (bornChain J m ζ N) Q ∧
    (∫ X,‖bornChain J m ζ N X‖ ∂Q) ≤ ((4*m^2-ζ)⁻¹)^N ∧
    (∫ X,bornChain J m ζ N X ∂Q) =
      ((below μ J hm hz).response χ (le_refl (0:ℝ)):ℂ)^N := by
  letI := wave_unit χ hχ
  rw [response_integral]
  exact born_chain_bound J m ζ (factor_subthreshold J hm hz) N

end UV.MassShell