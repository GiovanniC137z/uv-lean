import UV.LocalNormalSpectrumParseval
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Use the underlying real Hilbert space for the real Gaussian field. The real covariance at equal time does not double upon using a complex Fourier transform. -/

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

theorem real_pair (v w : Space) : ⟪v,w⟫_ℝ = (⟪v,w⟫).re := by
  rw [L2.inner_def,L2.inner_def]
  exact (integral_congr_ae (ae_of_all mom fun k =>
    (show ⟪v k,w k⟫_ℝ = RCLike.re ⟪v k,w k⟫ from real_inner_eq_re_inner ℂ (v k) (w k)))).trans
    (integral_re (L2.integrable_inner (𝕜:=ℂ) v w))

abbrev Samples (D : Region) := Lp ℝ 2 D.μ

theorem samples_sq (D : Region) (f : Samples D) : ‖f‖^2 = ∫ x, (f x)^2 ∂D.μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem countable_space : SecondCountableTopology Space := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : IsSeparable mom := isSeparable_of_sigmaFinite _
  infer_instance

theorem countable_samples (D : Region) : SecondCountableTopology (Samples D) := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : IsSeparable D.μ := isSeparable_of_sigmaFinite _
  infer_instance

variable (H : Packet h) (m : 0 < M)

theorem real_time (x y : S) : ⟪state H m x,state H m y⟫_ℝ = massive M h 0 (x-y) := by
  rw [real_pair,equal_time,Complex.ofReal_re]

theorem samples_mem (D : Region) (w : Space) :
    MemLp (fun x => ⟪state H m x,w⟫_ℝ) 2 D.μ := by
  simp_rw [real_pair]
  exact ((full_sample H m w).1.re).restrict D.set

theorem samples_bound (D : Region) (w : Space) :
    (∫ x, ⟪state H m x,w⟫_ℝ^2 ∂D.μ) ≤ ceiling M h * ‖w‖^2 := by
  have j := (samples_mem H m D w).integrable_norm_pow (p:=2) (by decide)
  simp only [Real.norm_eq_abs,sq_abs] at j
  refine le_trans (integral_mono j (((full_sample H m w).1.restrict D.set).integrable_norm_pow
    (p:=2) (by decide)) ?_) (spatial_bound H m D w)
  intro x
  dsimp only
  rw [real_pair,←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

end UV.LocalNormal.Spectrum
