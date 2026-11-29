import UV.ContinueTwoBandGradedContact
import UV.ContinueTwoBandSpatialWord
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Massive finite-slot relative scalar words at common momentum. Subtracting
the onsite coefficient before integration supplies one integrable spatial
hopping insertion and two carrier propagator bounds at the same shift. -/

noncomputable section
open MeasureTheory Matrix Complex Filter Finset
open scoped Matrix Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GradedHopping.resolvent_continuous (A : GradedHopping ι) {m : ℝ} (hm : 0<m) :
    Continuous (A.resolvent m) := by
  apply continuous_iff_continuousAt.mpr
  intro ξ
  have h := (differentiableAt_inverse (𝕜 := ℝ) (A.symbol_unit hm ξ)).continuousAt
  have hS : Continuous (A.symbol m) := by unfold symbol; fun_prop
  have he : A.resolvent m = (fun t => Ring.inverse (A.symbol m t)) := funext fun _ => Matrix.nonsing_inv_eq_ringInverse _
  rw [he]
  exact h.comp hS.continuousAt

theorem GradedHopping.interpolation_derivative (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (ξ r : ℝ) :
    HasDerivAt (fun t : ℝ => (A.scale t).resolvent m ξ)
      (-((A.scale r).resolvent m ξ * A.hop * (A.scale r).resolvent m ξ)) r := by
  let B := (A.scale r).symbol m ξ
  have hu := (A.scale r).symbol_unit hm ξ
  have hI : HasFDerivAt Ring.inverse _ B := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
  have hd : HasDerivAt (fun t : ℝ => (A.scale t).symbol m ξ) A.hop r := by
    change HasDerivAt (fun t : ℝ => (I*ξ) • 1 + ((m:ℂ) • A.beta + (t:ℂ) • A.hop)) A.hop r
    exact HasDerivAt.const_add _ (HasDerivAt.const_add _ (by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_smul] using (Complex.ofRealCLM.hasDerivAt (x := r)).smul_const A.hop))
  simpa [Function.comp_def,B,GradedHopping.resolvent,Matrix.nonsing_inv_eq_ringInverse,
    ←Ring.inverse_unit hu.unit,hu.unit_spec] using hI.comp_hasDerivAt r hd

theorem GradedHopping.contact_frequency (A : GradedHopping ι) {m : ℝ} (hm : 0<m) (b : ℝ)
    (V : Matrix ι ι ℂ) (hV : A.beta*V=-(V*A.beta)) :
    Integrable (fun ξ : ℝ => (A.resolvent m (ξ+b)*V).trace) ∧
      (∫ ξ : ℝ, ‖(A.resolvent m (ξ+b)*V).trace‖) ≤ (Fintype.card ι:ℝ)*‖A.hamiltonian m‖*‖V‖*(Real.pi/m) := by
  let C := (Fintype.card ι:ℝ)*‖A.hamiltonian m‖*‖V‖
  let μ := measurePreserving_add_right (volume : Measure ℝ) b
  have h := twoBand_frequency_integral hm
  have hi : Integrable (fun ξ : ℝ => (twoBandFrequencyBound m (ξ+b))^2) :=
    μ.integrable_comp_of_integrable h.1
  have he : (∫ ξ : ℝ, (twoBandFrequencyBound m (ξ+b))^2)=Real.pi/m :=
    (μ.integral_comp (Homeomorph.addRight b).measurableEmbedding _).trans h.2
  have hC : Continuous (fun ξ : ℝ => (A.resolvent m (ξ+b)*V).trace) :=
    (((A.resolvent_continuous hm).comp (continuous_id.add continuous_const)).matrix_mul continuous_const).matrix_trace
  have hf := (hi.const_mul C).mono' hC.aestronglyMeasurable (ae_of_all _ fun s => A.contact_bound hm _ V hV)
  refine ⟨hf,(integral_mono hf.norm (hi.const_mul C) (fun s => A.contact_bound hm _ V hV)).trans_eq ?_⟩
  rw [integral_const_mul,he]

def gradedScalarProduct (A : ℕ → GradedHopping ι) (m r : ℝ) (b : ℕ → ℝ) (ξ : ℝ) :
    ℕ → Matrix ι ι ℂ
  | 0 => 1
  | n+1 => gradedScalarProduct A m r b ξ n * ((A n).scale r).resolvent m (ξ+b n)

def gradedRelativeTrace (A : ℕ → GradedHopping ι) (m : ℝ) (b : ℕ → ℝ) (n : ℕ) (ξ : ℝ) :=
  (gradedScalarProduct A m 1 b ξ n - gradedScalarProduct A m 0 b ξ n).trace

variable [Nonempty ι]

private theorem graded_scalar_norm (A : ℕ → GradedHopping ι) {m : ℝ} (hm : 0<m) (r : ℝ)
    (b : ℕ → ℝ) (ξ : ℝ) (n : ℕ) : ‖gradedScalarProduct A m r b ξ n‖ ≤ (max 1 m⁻¹)^n := by
  induction n with
  | zero => simp [gradedScalarProduct]
  | succ n ih =>
    apply (norm_mul_le _ _).trans
    rw [pow_succ]
    exact mul_le_mul ih (((A n).scale r|>.resolvent_bound hm _).trans
      ((twoBand_resolvent_bound hm 0 _).2.trans (le_max_right _ _))) (norm_nonneg _) (pow_nonneg (le_max_of_le_left zero_le_one) _)

private theorem graded_difference_norm (A : ℕ → GradedHopping ι) {m : ℝ} (hm : 0<m)
    (b : ℕ → ℝ) (ξ : ℝ) (n : ℕ) :
    ‖gradedScalarProduct A m 1 b ξ n - gradedScalarProduct A m 0 b ξ n‖ ≤
      (max 1 m⁻¹)^n * ∑ j ∈ range n, (twoBandFrequencyBound m (ξ+b j))^2 * ‖(A j).hop‖ := by
  let C := max 1 m⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  let F := fun j => (twoBandFrequencyBound m (ξ+b j))^2 * ‖(A j).hop‖
  let P := fun r j => gradedScalarProduct A m r b ξ j
  let R := fun r j => ((A j).scale r).resolvent m (ξ+b j)
  change ‖P 1 n - P 0 n‖ ≤ C^n * ∑ j ∈ range n, F j
  induction n with
  | zero => simp [P,gradedScalarProduct]
  | succ n ih =>
    have hr : ‖R 1 n‖ ≤ C := (((A n).scale 1).resolvent_bound hm _).trans
      ((twoBand_resolvent_bound hm 0 _).2.trans (le_max_right _ _))
    have hΔ : ‖R 1 n-R 0 n‖ ≤ F n := by
      simpa [R,F,mul_comm] using (A n).interpolation_bound hm (ξ+b n) 1 0
    have hP := graded_scalar_norm A hm 0 b ξ n
    have hF : 0 ≤ F n := (norm_nonneg _).trans hΔ
    change ‖P 1 n*R 1 n-P 0 n*R 0 n‖ ≤ _
    rw [show P 1 n*R 1 n-P 0 n*R 0 n=(P 1 n-P 0 n)*R 1 n+P 0 n*(R 1 n-R 0 n) by noncomm_ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
    apply (add_le_add (mul_le_mul ih hr (norm_nonneg _) ((norm_nonneg _).trans ih))
      (mul_le_mul hP hΔ (norm_nonneg _) (pow_nonneg (zero_le_one.trans hC) _))).trans
    rw [pow_succ,sum_range_succ,mul_add,mul_right_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hC) _) hC) hF) _

theorem graded_relative_trace_bound (A : ℕ → GradedHopping ι) {m : ℝ} (hm : 0<m) (b : ℕ → ℝ)
    (n : ℕ) (ξ : ℝ) :
    ‖gradedRelativeTrace A m b n ξ‖ ≤ (Fintype.card ι:ℝ)*(max 1 m⁻¹)^n *
      ∑ j ∈ range n, (twoBandFrequencyBound m (ξ+b j))^2 * ‖(A j).hop‖ :=
  (graded_slot_trace_norm _).trans ((mul_le_mul_of_nonneg_left (graded_difference_norm A hm b ξ n)
    (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

end UV.SectorPlane
