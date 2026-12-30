import UV.LocalNormalSpectrumTrace
import UV.LocalNormalSpectrumOperator
import UV.ContinueCollarCompactBasis
import UV.ContinueCollarHilbertSchmidtCompact

/-! The region covariance has trace V in every orthonormal basis. The trace estimate also implies compactness, so the positive eigenbasis exists. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

open UV.CollarEigenmode

variable (H : Packet h) (m : 0 < M) (v : massive M h 0 0 = 1) (D : Region)
include v

theorem covariance_trace {J : Type} (b : HilbertBasis J ℝ (Samples D)) :
    HasSum (fun i => ⟪b i,covariance H m D (b i)⟫_ℝ) D.V := by
  apply (adjoint_trace H m v D b).congr_fun
  intro i
  rw [covariance_form,real_inner_self_eq_norm_sq]

theorem covariance_compact : IsCompactOperator (covariance H m D) := by
  obtain ⟨_,b,_⟩ := exists_hilbertBasis ℝ (Samples D)
  apply compact_of_square_columns b
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((adjoint_trace H m v D b).summable.mul_left (‖analysis H m D‖^2))
  intro i
  rw [covariance,ContinuousLinearMap.comp_apply,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((analysis H m D).le_opNorm _) _

theorem diagonal : ∃ (J : Type) (_ : Countable J)
    (b : HilbertBasis J ℝ (Samples D)) (w : J → ℝ),
    (∀ j, covariance H m D (b j) = w j • b j) ∧
    (∀ j, w j ∈ Icc 0 (ceiling M h)) ∧ HasSum w D.V := by
  have p := covariance_pos H m D
  obtain ⟨J,b,w,r⟩ := compact_symmetric_eigenbasis (covariance H m D)
    (covariance_compact H m v D)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp p.isSelfAdjoint)
  have a (i : J) : ⟪b i,covariance H m D (b i)⟫_ℝ = w i := by
    rw [r,inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one]
  refine ⟨J,countable_region D b,b,w,r,fun i => ?_,(covariance_trace H m v D b).congr_fun
    fun i => (a i).symm⟩
  have l := p.inner_nonneg_right (b i)
  rw [a] at l
  have u := (covariance H m D).le_opNorm (b i)
  rw [r,norm_smul,b.orthonormal.norm_eq_one,mul_one,mul_one,Real.norm_of_nonneg l] at u
  exact ⟨l,u.trans (covariance_norm H m D)⟩

end UV.LocalNormal.Spectrum
