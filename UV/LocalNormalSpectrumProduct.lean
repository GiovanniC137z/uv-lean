import UV.LocalNormalSpectrumCylinder
import UV.LocalNormalSpectrumScalar

/-! For orthogonal readout vectors, identify the finite joint law by its characteristic function. Degenerate eigenvalues need no division. -/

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

variable {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (b : HilbertBasis I ℝ P) (v : J → P)

def vector (x : I → ℝ) (j : J) := fieldVar b (v j) x

theorem vector_meas : Measurable (vector b v) :=
  measurable_pi_lambda _ fun j => (Lp.stronglyMeasurable (fieldVar b (v j))).measurable

def project (w : J → ℝ) (x : J → ℝ) (j : J) := √(w j) * x j

theorem project_meas (w : J → ℝ) : Measurable (project w) := by
  unfold project
  fun_prop

variable [Fintype J]

theorem dual_pair (L : StrongDual ℝ (J → ℝ)) : ∃ c : J → ℝ, ∀ y, L y = pairing c y := by
  let c := fun j : J => L.comp (.single ℝ (fun _ : J => ℝ) j) 1
  refine ⟨c,fun y => ?_⟩
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : J => ℝ) L y]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := (L.comp (.single ℝ (fun _ : J => ℝ) j)).map_smul (y j) (1:ℝ)
  simpa [c,smul_eq_mul,mul_comm] using e

theorem product_law [Countable I] (w : J → ℝ)
    (d : ∀ c : J → ℝ, ‖∑ j, c j • v j‖^2 = power (fun j => c j * √(w j))) :
    (white I).map (vector b v) = (iid J).map (project w) := by
  letI : IsProbabilityMeasure (iid J) := by unfold iid; infer_instance
  apply Measure.ext_of_charFunDual
  funext L
  obtain ⟨c,r⟩ := dual_pair L
  rw [charFunDual_apply,charFunDual_apply,
    integral_map (vector_meas b v).aemeasurable (by fun_prop),
    integral_map (project_meas w).aemeasurable (by fun_prop)]
  simp_rw [r]
  have u := cylinder_char b v c
  rw [d] at u
  have k (x : J → ℝ) : pairing c (project w x) = pairing (fun j => c j * √(w j)) x := by
    simp only [pairing,project,mul_assoc]
  simp_rw [k]
  have a := white_vector (fun j => c j * √(w j)) 1
  simp only [one_mul,one_pow] at a
  exact u.trans a.symm

theorem joint_price [Countable I] (w : J → ℝ)
    (d : ∀ c : J → ℝ, ‖∑ j, c j • v j‖^2 = power (fun j => c j * √(w j)))
    (p : ∀ j, 0 ≤ w j) {ε : ℝ} (u : ∀ j, 4*ε*w j ≤ 1) :
    (∫ x, exp (ε*∑ j, (fieldVar b (v j) x)^2) ∂white I) =
      exp (∑ j, price ε (w j)) := by
  let f := fun y : J → ℝ => exp (ε*∑ j, (y j)^2)
  have m : Measurable f := by unfold f; fun_prop
  change (∫ x, f (vector b v x) ∂white I) = _
  rw [←integral_map (vector_meas b v).aemeasurable m.aestronglyMeasurable,product_law b v w d,
    integral_map (project_meas w).aemeasurable m.aestronglyMeasurable]
  simp only [f,project,mul_pow,fun j => sq_sqrt (p j)]
  exact finite_price w u

end UV.LocalNormal.Spectrum
