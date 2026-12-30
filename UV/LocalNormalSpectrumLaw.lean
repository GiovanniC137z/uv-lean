import UV.LocalNormalSpectrumProcess
import UV.MagneticConversionClusterExpect

/-! Exact finite-dimensional law for arbitrary space-time measurements of the same Gaussian field. This is the covariance used by the connected-density calculations, including repeated points. -/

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

variable {H : Packet h} {m : 0 < M} {b : HilbertBasis I ℝ Ambient}
namespace Process
variable (A : Process H m b)

open Matrix UV.MarkedPhoton

variable [Fintype J] [DecidableEq J] (v : massive M h 0 0 = 1)

omit [DecidableEq J] in
theorem covariance_quadratic (t : J → ℝ) (x : J → S) (c : J → ℝ) :
    ‖∑ j, c j • point H m (t j) (x j)‖^2 =
      c ⬝ᵥ ((normal H m v).cov t x *ᵥ c) := by
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,point_real,
    dotProduct,mulVec,Cluster.Field.cov,normal,Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem finite_law (t : J → ℝ) (x : J → S) :
    MeasurePreserving (A.readings t x) (white I) (law ((normal H m v).cov t x)) := by
  letI := countable_ambient b
  refine ⟨A.readings_meas t x,?_⟩
  have r := (normal H m v).gaussian J t x
  rw [A.readings_law,law_exact (A:=(normal H m v).cov t x) r]
  let f := fun j => point H m (t j) (x j)
  apply gaussian_projection_law_eq
  intro c
  have a := cylinder_char b f c
  rw [show ‖∑ j, c j • f j‖^2 = _ from covariance_quadratic v t x c] at a
  simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat] at a
  unfold photonCharacteristic
  rw [integral_map (vector_meas b f).aemeasurable (by fun_prop)]
  exact a

theorem continuum_average (t : J → ℝ) (x : J → S) {f : Sample J → ℂ} (g : Measurable f) :
    (∫ u, f (A.readings t x u) ∂white I) = avg ((normal H m v).cov t x) f := by
  rw [avg_law _ g,←(A.finite_law v t x).map_eq,
    integral_map (A.readings_meas t x).aemeasurable g.aestronglyMeasurable]

end Process

end UV.LocalNormal.Spectrum
