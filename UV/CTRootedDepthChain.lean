import UV.CTRootedDepthEnvelope

/-! A chain admits two estimates. A completed trace uses the
odd-contact cancellation. A chain that is to receive another
insertion has an extra free frequency factor from that insertion.
This distinction avoids using a scalar absolute value before the
cancellation in the one-contact case. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

structure CTDepthChain (D : CTDepthModel ι) (F : CTDepthField Q Mat) : Prop where
  close : CTDepthEnvelope (fun r s t x => ‖(F r s t x).trace‖)
  extend : ∀ b : Q → ℝ, CTDepthEnvelope (fun r s t x =>
    twoBandFrequencyBound D.m (x.1+b s)*‖F r s t x‖)

theorem ct_freq_nonneg (m y : ℝ) : 0 ≤ twoBandFrequencyBound m y := by
  unfold twoBandFrequencyBound
  positivity

namespace CTDepthChain

variable {D : CTDepthModel ι} {F G : CTDepthField Q (Matrix ι ι ℂ)}

theorem zero : CTDepthChain D (fun _ (_ : Q) _ _ => 0) := by
  constructor
  · simp only [Matrix.trace_zero,norm_zero]; exact .zero
  · intro b; simp only [norm_zero,mul_zero]; exact .zero

theorem add (hf : CTDepthChain D F) (hg : CTDepthChain D G) :
    CTDepthChain D (fun r s t x => F r s t x + G r s t x) := by
  constructor
  · apply (hf.close.add hg.close).mono
    intro r s t x
    rw [Matrix.trace_add]
    exact norm_add_le _ _
  · intro b
    apply ((hf.extend b).add (hg.extend b)).mono
    intro r s t x
    dsimp only
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (ct_freq_nonneg _ _)

theorem sum {J : Type*} (S : Finset J) {A : J → CTDepthField Q Mat} (h : ∀ j, CTDepthChain D (A j)) :
    CTDepthChain D (fun r s t x => ∑ j ∈ S, A j r s t x) := by
  classical
  induction S using Finset.induction with
  | empty => simp only [sum_empty]; exact .zero
  | insert j S hj ih => simp only [sum_insert hj]; exact (h j).add ih

theorem scale (hf : CTDepthChain D F) (u : Q → ℂ) {K : ℝ} (hu : ∀ s, ‖u s‖ ≤ K) :
    CTDepthChain D (fun r s t x => u s • F r s t x) := by
  have h (s) : ‖u s‖ ≤ |K| := (hu s).trans (le_abs_self _)
  constructor
  · apply (hf.close.scale (.const |K|) (fun _ => abs_nonneg _) (fun _ _ _ _ => norm_nonneg _)).mono
    intro r s t x
    rw [Matrix.trace_smul,norm_smul]
    exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)
  · intro b
    apply ((hf.extend b).scale (.const |K|) (fun _ => abs_nonneg _)
      (fun _ _ _ _ => mul_nonneg (ct_freq_nonneg _ _) (norm_nonneg _))).mono
    intro r s t x
    dsimp only
    rw [norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (h _) (mul_nonneg (ct_freq_nonneg _ _) (norm_nonneg _))

theorem neg (hf : CTDepthChain D F) : CTDepthChain D (fun r s t x => -F r s t x) := by
  simpa only [neg_one_smul] using hf.scale (fun _ => -1) (K := 1) (by simp)

theorem insert (hf : CTDepthChain D F) (b : Q → ℝ) {V : CTDepthField Q Mat}
    (hv : CTBudget (fun r (p : Q × CTLambda × GradedChargedLoop) => ‖V r p.1 p.2.1 p.2.2‖))
    (hg : ∀ r s t x, ‖G r s t x‖ ≤ twoBandFrequencyBound D.m (x.1+b s)) :
    CTDepthChain D (fun r s t x => G r s t x * V r s t x * F r s t x) := by
  obtain ⟨B,hB,h0,h⟩ := hv.cap
  have hw : CTDepthEnvelope (fun r s t x => ‖G r s t x * V r s t x * F r s t x‖) := by
    apply ((hf.extend b).scale hB h0
      (fun _ _ _ _ => mul_nonneg (ct_freq_nonneg _ _) (norm_nonneg _))).mono
    intro r s t x
    apply (norm_mul_le _ _).trans
    dsimp only
    rw [← mul_assoc,mul_comm (B r)]
    exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul (hg r s t x) (h r (s,t,x)) (norm_nonneg _) (ct_freq_nonneg _ _))) (norm_nonneg _)
  constructor
  · exact (hw.scale (.const (Fintype.card ι:ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun _ _ _ _ => norm_nonneg _)).mono (fun _ _ _ _ => graded_slot_trace_norm _)
  · intro c
    apply (hw.scale (.const D.m⁻¹) (fun _ => inv_nonneg.mpr D.pos.le) (fun _ _ _ _ => norm_nonneg _)).mono
    exact fun _ _ _ _ => mul_le_mul_of_nonneg_right (twoBand_resolvent_bound D.pos 0 _).2 (norm_nonneg _)

end CTDepthChain
end UV.SectorPlane
