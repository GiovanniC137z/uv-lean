import UV.OpticalEndpointBulkCycles
import UV.OpticalEndpointBulkModes

/-! The measured sine transform has exactly unit L² mass at every positive optical depth. The boundary atom at zero contributes nothing. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open UV.OpticalBulk
open scoped FourierTransform SchwartzMap
namespace NormalPacket
variable (H : NormalPacket)

theorem full_mass : (∫ u,sineIntegral H.h u^2)=π := by
  have h:=UV.RootMagneticPlancherel.schwartz_fourier_square_integral H.oddSchwartz
  rw [H.odd_mass] at h
  have w (ξ : ℝ) : ‖𝓕 H.oddSchwartz ξ‖^2=4*sineIntegral H.h (2*π*ξ)^2 := by
    rw [H.cycles,norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs]
    norm_num
  simp_rw [w] at h
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun u=>sineIntegral H.h u^2),
    smul_eq_mul,abs_of_pos (by positivity : 0<(2*π)⁻¹)] at h
  field_simp at h
  linarith

theorem read_double {a : ℝ} (ha : 0<a) : (∫ η,H.read a η^2)=2 := by
  simp only [read,mul_pow,sq_sqrt ha.le,sq_sqrt (by positivity : 0≤(2:ℝ)/π)]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun u=>sineIntegral H.h u^2),
    H.full_mass,abs_of_pos (inv_pos.mpr ha),smul_eq_mul]
  field_simp

theorem read_unit {a : ℝ} (ha : 0<a) : (∫ η in Ioi (0:ℝ),H.read a η^2)=1 := by
  have q:=integral_comp_neg_Ioi 0 (fun η=>H.read a η^2)
  simp only [H.read_neg,neg_sq,neg_zero] at q
  have h:=H.read_double ha
  have c:=integral_add_compl (measurableSet_Ioi (a:=(0:ℝ)))
    (Integrable.of_integral_ne_zero (h.trans_ne (by norm_num)))
  rw [compl_Ioi,←q,h] at c
  linarith

theorem read_mass {a : ℝ} (ha : 0<a) :
    (∫⁻ η,ENNReal.ofReal (H.read a η^2) ∂normals)=1 := by
  have u:=H.read_unit ha
  rw [normals,lintegral_add_measure,lintegral_dirac,H.read_zero,
    ←ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero
      (u.trans_ne one_ne_zero)) (ae_of_all _ fun _=>sq_nonneg _),u]
  simp

end NormalPacket

end UV.OpticalMoment
