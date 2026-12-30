import UV.LocalNormalSpectrumProjection
import UV.LocalNormalSpectrumModes

/-! An almost sure Parseval identity for the spatial integral of the squared field. All countably many probe identities are imposed on the same full-measure event. -/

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
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable {H : Packet h} {m : 0 < M} {b : HilbertBasis I ℝ G}
namespace Wave
variable (A : Wave H m b) (D : Region)

def square (u : I → ℝ) := ∫ z, A.X (z,u)^2 ∂D.μ

theorem square_meas : Measurable (A.square D) :=
  ((A.meas.pow_const 2).stronglyMeasurable.integral_prod_left' (μ:=D.μ)).measurable

theorem square_mean (v : massive M h 0 0 = 1) :
    Integrable (A.square D) (white I) ∧ (∫ u, A.square D u ∂white I) = D.V := by
  have r := (A.joint D).integrable_norm_pow (p:=2) (by decide)
  simp only [Real.norm_eq_abs,sq_abs] at r
  refine ⟨r.integral_prod_right,?_⟩
  change (∫ u, ∫ z, A.X (z,u)^2 ∂D.μ ∂white I) = D.V
  rw [←integral_integral_swap (f:=fun z u => A.X (z,u)^2) r]
  simp only [A.variance,v,integral_const,smul_eq_mul,mul_one,D.mass]

theorem square_series (e : HilbertBasis J ℝ (Samples D)) :
    ∀ᵐ u ∂white I, HasSum (fun j => (fieldVar b (A.lift (modeRead H m D e j)) u)^2) (A.square D u) := by
  letI := countable_region D e
  filter_upwards [A.spatial D,ae_all_iff.mpr (fun j => A.probe_law D (e j))] with u ku hu
  let f : Samples D := ku.toLp _
  have d : ‖f‖^2 = A.square D u := by
    rw [samples_sq]
    exact integral_congr_ae (ku.coeFn_toLp.mono fun _ eq => congrArg (fun x : ℝ => x^2) eq)
  rw [←d]
  apply (sum_sq e f).congr_fun
  intro j
  rw [modeRead,←hu j,L2.inner_def]
  apply congrArg (fun x : ℝ => x^2)
  apply integral_congr_ae
  filter_upwards [ku.coeFn_toLp] with z ez
  change _ = ⟪ku.toLp _ z,e j z⟫_ℝ
  rw [ez,RCLike.inner_apply,conj_trivial]

end Wave

end UV.LocalNormal.Spectrum
