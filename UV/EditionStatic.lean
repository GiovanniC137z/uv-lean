import UV.PauliCutBasis
import UV.ContinuationSectorPlane

/-! Local static heat term on the chosen spatial slice. The input
polynomial is the flat coefficient cited by the manuscript. The axis
lives on the unit sphere in that slice, independently of the carrier. -/
noncomputable section
namespace UV.StaticHeat
open Matrix PauliCut SectorPlane
open scoped RealInnerProductSpace
abbrev Axis := UnitVector Spatial

def spin (a : Axis) (B : Spatial) : Two :=
  ∑ i : Fin 3, (↑(a.val i * ⟪a.val,B⟫) : ℂ) • pauli i

theorem traceless (a : Axis) (B : Spatial) : (spin a B).trace = 0 := by
  have hz (i) : (pauli i).trace=0 := by
    fin_cases i <;> norm_num [pauli,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  simp [spin,Matrix.trace_sum,Matrix.trace_smul,hz]

theorem quadratic (a : Axis) (B : Spatial) :
    (spin a B * spin a B).trace = 2 * (↑⟪a.val,B⟫ : ℂ)^2 := by
  have hp (i j) : (pauli i * pauli j).trace = if i=j then 2 else 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [pauli,Matrix.trace,Matrix.diag,mul_apply,Fin.sum_univ_succ,Complex.I_sq]
  have hu : ∑ i, (a.val i)^2 = 1 := by
    have h : ‖a.val‖^2 = 1 := by rw [a.property,one_pow]
    simpa only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] using h
  have hu' : ∑ i, (a.val i : ℂ)^2 = 1 := by exact_mod_cast hu
  unfold spin
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,smul_mul_assoc,mul_smul_comm,
    Matrix.trace_smul,hp,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [←one_mul (2 * (↑⟪a.val,B⟫ : ℂ)^2),←hu',Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- The three independent entries of the spatial commutator, with
the U(1) curvature acting as a scalar on spin. -/
def curvature (B : Spatial) : Matrix (Fin 3) (Fin 3) ℂ :=
  (-Complex.I) • !![(0:ℂ),↑(B 2),-↑(B 1);-↑(B 2),0,↑(B 0);↑(B 1),-↑(B 0),0]

theorem contracted (B : Spatial) :
    (∑ i, ∑ j, curvature B i j ^ 2) = -2 * (‖B‖^2 : ℝ) := by
  simp [curvature,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,Fin.sum_univ_succ,
    mul_pow,Complex.I_sq]
  ring

def flat (a : Axis) (B ΔB : Spatial) : Two :=
  (1/2 : ℂ) • (spin a B * spin a B) +
  ((∑ i, ∑ j, curvature B i j ^ 2)/12) • (1 : Two) + (1/6 : ℂ) • spin a ΔB

theorem coefficient (a : Axis) (B ΔB : Spatial) :
    (flat a B ΔB).trace / 2 = ↑(⟪a.val,B⟫^2/2 - ‖B‖^2/6 : ℝ) := by
  simp only [flat,contracted,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,
    quadratic,traceless,Matrix.trace_one,Fintype.card_fin]
  push_cast
  ring

open MeasureTheory

/-- The second moment of the spatial projection is the only shell
input used by the cancellation. -/
theorem average (B : Spatial) (μ : Measure Axis) [IsProbabilityMeasure μ]
    (his : ∀ i j : Fin 3, (∫ a, a.val i * a.val j ∂μ) = if i=j then 1/3 else 0) :
    (∫ a, ⟪a.val,B⟫^2/2 - ‖B‖^2/6 ∂μ) = 0 := by
  let f := fun i j : Fin 3 => fun a : Axis => (B i*B j/2) * (a.val i * a.val j)
  have hi (i j) : Integrable (f i j) μ := by
    refine Integrable.const_mul ?_ _
    apply (integrable_const (1:ℝ)).mono'
    · have h (k : Fin 3) : Continuous fun a : Axis => a.val k :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp continuous_subtype_val
      exact ((h i).mul (h j)).aestronglyMeasurable
    · filter_upwards with a
      rw [norm_mul]
      exact (mul_le_mul (PiLp.norm_apply_le a.val i) (PiLp.norm_apply_le a.val j)
        (norm_nonneg _) (norm_nonneg _)).trans (by rw [a.property,one_mul])
  have hx (a : Axis) : ⟪a.val,B⟫^2/2 = ∑ i, ∑ j, f i j a := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,f,Fin.sum_univ_succ]
    ring
  have hj (i) := integrable_finset_sum Finset.univ (fun j _ => hi i j)
  simp_rw [hx]
  rw [integral_sub (integrable_finset_sum Finset.univ (fun i _ => hj i)) (integrable_const _),
    integral_finset_sum _ (fun i _ => hj i)]
  have he (i : Fin 3) : (∫ a, ∑ j, f i j a ∂μ) = ∑ j, (B i * B j / 2) * (if i=j then 1/3 else 0) := by
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    simp only [f,integral_const_mul,his]
  change (∑ i, (∫ a, ∑ j, f i j a ∂μ)) - _ = _
  simp_rw [he]
  simp [Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  ring

end UV.StaticHeat
