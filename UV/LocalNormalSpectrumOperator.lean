import UV.LocalNormalSpectrumAnalysis

/-! The positive spatial covariance is the integral operator with the literal massive packet kernel. Its norm is bounded by the spectral supremum for every region. -/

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

variable (H : Packet h) (m : 0 < M) (D : Region)

def covariance : Samples D →L[ℝ] Samples D := (analysis H m D).comp (analysis H m D).adjoint

theorem covariance_pos : (covariance H m D).IsPositive :=
  (analysis H m D).isPositive_self_comp_adjoint

theorem covariance_norm : ‖covariance H m D‖ ≤ ceiling M h := by
  have e := ContinuousLinearMap.norm_adjoint_comp_self (analysis H m D).adjoint
  rw [ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.adjoint.norm_map,←sq] at e
  exact e.le.trans ((pow_le_pow_left₀ (norm_nonneg _) (analysis_le H m D) 2).trans_eq
    (sq_sqrt (ceiling_nn m h)))

theorem covariance_form (f g : Samples D) :
    ⟪f,covariance H m D g⟫_ℝ = ⟪(analysis H m D).adjoint f,(analysis H m D).adjoint g⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_left (analysis H m D) ((analysis H m D).adjoint g) f).symm

theorem kernel_pair (x : S) (f : Samples D) :
    Integrable (fun y => massive M h 0 (x-y) * f y) D.μ ∧
    ⟪state H m x,(analysis H m D).adjoint f⟫_ℝ =
      ∫ y, massive M h 0 (x-y) * f y ∂D.μ := by
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  have a : (fun y => ⟪analysis H m D (state H m x) y,f y⟫_ℝ) =ᵐ[D.μ]
      fun y => massive M h 0 (x-y) * f y := by
    filter_upwards [analysis_ae H m D (state H m x)] with y ey
    rw [ey,real_inner_comm (state H m x),real_time,RCLike.inner_apply,conj_trivial,mul_comm]
  exact ⟨(L2.integrable_inner (𝕜:=ℝ) (analysis H m D (state H m x)) f).congr a,integral_congr_ae a⟩

theorem kernel (f : Samples D) :
    ⇑(covariance H m D f) =ᵐ[D.μ] fun x => ∫ y, massive M h 0 (x-y) * f y ∂D.μ :=
  (analysis_ae H m D ((analysis H m D).adjoint f)).trans (.of_forall fun x => (kernel_pair H m D x f).2)

end UV.LocalNormal.Spectrum
