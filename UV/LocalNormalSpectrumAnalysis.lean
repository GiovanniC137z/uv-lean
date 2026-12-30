import UV.LocalNormalSpectrumReal

/-! Analysis of real samples on L²(D). Taking the real part of the complex transform preserves the required norm bound. -/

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

def samples : Space →ₗ[ℝ] Samples D where
  toFun w := (samples_mem H m D w).toLp _
  map_add' w u := by
    rw [←MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun x => inner_add_right _ _ _)
  map_smul' c w := by
    rw [RingHom.id_apply,←MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun x => inner_smul_right _ _ _)

theorem samples_ae (w : Space) :
    ⇑(samples H m D w) =ᵐ[D.μ] fun x => ⟪state H m x,w⟫_ℝ := (samples_mem H m D w).coeFn_toLp

theorem samples_norm (w : Space) :
    ‖samples H m D w‖^2 = ∫ x, ⟪state H m x,w⟫_ℝ^2 ∂D.μ := by
  rw [samples_sq]
  exact integral_congr_ae ((samples_ae H m D w).mono fun _ eq => congrArg (fun x : ℝ => x^2) eq)

theorem samples_le (w : Space) : ‖samples H m D w‖ ≤ √(ceiling M h) * ‖w‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [samples_norm,mul_pow,sq_sqrt (ceiling_nn m h)]
  exact samples_bound H m D w

def analysis : Space →L[ℝ] Samples D :=
  (samples H m D).mkContinuous _ (samples_le H m D)

theorem analysis_le : ‖analysis H m D‖ ≤ √(ceiling M h) :=
  LinearMap.mkContinuous_norm_le _ (sqrt_nonneg _) _

theorem analysis_ae (w : Space) :
    ⇑(analysis H m D w) =ᵐ[D.μ] fun x => ⟪state H m x,w⟫_ℝ := samples_ae H m D w

theorem analysis_norm (w : Space) :
    ‖analysis H m D w‖^2 = ∫ x, ⟪state H m x,w⟫_ℝ^2 ∂D.μ := samples_norm H m D w

end UV.LocalNormal.Spectrum
