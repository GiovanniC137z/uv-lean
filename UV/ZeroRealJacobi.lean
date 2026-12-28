import UV.MatrixJacobi
import UV.ZeroScoreCovariance

/-! Real variations of complex finite determinants on the physical
axis. The logarithmic derivative is a quotient of actual derivatives. -/

noncomputable section
open Matrix Filter UV.MaxwellTranslation
open scoped Matrix.Norms.Frobenius Topology
namespace UV.ThermalTrace

set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B : ℝ → Matrix ι ι ℂ} {H : Matrix ι ι ℂ} {t : ℝ}

open private determinantMultilinear from UV.MatrixJacobi

omit [DecidableEq ι] in
theorem matrix_path (d : ∀ i j, HasDerivAt (fun s => A s i j) (H i j) t) :
    HasDerivAt A H t := by
  let f : (ι → ι → ℂ) →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun a => Matrix.of a
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : HasDerivAt (fun s i j => A s i j) (fun i j => H i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (d i)
  exact (f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h)

theorem real_jacobi (d : HasDerivAt A H t) :
    HasDerivAt (fun s => (A s).det) ((A t).adjugate * H).trace t := by
  let g : Matrix ι ι ℂ →ₗ[ℝ] (ι → ι → ℂ) :=
    { toFun := fun a i j => a i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h := g.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d
  have ha := ((determinantMultilinear (n:=ι)).hasFDerivAt (A t)).restrictScalars ℝ
  convert (ha.comp_hasDerivAt t h) using 1
  change ((A t).adjugate * H).trace =
    (determinantMultilinear (n:=ι)).linearDeriv (A t) H
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change ((A t).adjugate * H).trace = ∑ i, ((A t).updateRow i (H i)).det
  simp_rw [UV.determinant_updateRow_adjugate]
  rw [Matrix.trace_mul_comm]
  rfl

theorem jacobi_ratio (d : HasDerivAt A H t) :
    deriv (fun s => (A s).det) t / (A t).det = ((A t)⁻¹ * H).trace := by
  rw [(real_jacobi d).deriv,Matrix.inv_def,smul_mul_assoc,Matrix.trace_smul,
    smul_eq_mul,Ring.inverse_eq_inv]
  ring

theorem matrix_inverse_path (d : HasDerivAt A H t) (h : IsUnit (A t)) :
    HasDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹ * H * (A t)⁻¹)) t := by
  simp only [nonsing_inv_eq_ringInverse]
  let u := h.unit
  exact ((hasFDerivAt_ringInverse (𝕜:=ℝ) u).comp_hasDerivAt t d).congr_deriv (by
    simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mulLeftRight_apply]
    rw [← h.unit_spec,Ring.inverse_unit]
    rfl)

omit [DecidableEq ι] in
theorem trace_path (d : HasDerivAt A H t) :
    HasDerivAt (fun s => (A s).trace) H.trace t :=
  (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t d

end UV.ThermalTrace