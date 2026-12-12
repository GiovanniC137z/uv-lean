import UV.NeutralTipRadialGrid
/-! Restrict any stationary grid to a block of successive samples. -/
noncomputable section
namespace UV.OpticalPairVolume
open MeasureTheory ProbabilityTheory
open scoped ENNReal

open private step step_integral push mpush grid_head start mstart from UV.NeutralTipRadialGrid
private def selectBlock (i k : ℕ) (p : NeutralGrid) : NeutralGrid := fun j => p (i+min j k)
private theorem meas_block (i k : ℕ) : Measurable (selectBlock i k) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

private theorem select_zero {h : ℝ} (hh : 0<h) (k j : ℕ) :
    (neutralGridLaw h (j+k)).map (selectBlock 0 k) = neutralGridLaw h k := by
  induction k with
  | zero =>
    rw [Nat.add_zero,neutralGridLaw,←grid_head hh j,Measure.map_map mstart (measurable_pi_apply 0)]
    congr 1
    funext p i
    simp [selectBlock,start]
  | succ k ih =>
    change (step h ∘ₘ neutralGridLaw h (j+k)).map (selectBlock 0 (k+1))=step h ∘ₘ neutralGridLaw h k
    rw [←ih]
    apply Measure.ext_of_lintegral
    intro f mf
    have me : Measurable (fun p => f (selectBlock 0 (k+1) p)) := mf.comp (meas_block 0 (k+1))
    rw [lintegral_map mf (meas_block ..),Measure.lintegral_bind (step h).aemeasurable me.aemeasurable,
      Measure.lintegral_bind (step h).aemeasurable mf.aemeasurable,lintegral_map mf.lintegral_kernel (meas_block ..)]
    apply lintegral_congr
    intro p
    rw [step_integral hh p _ me,step_integral hh _ _ mf]
    have eq (s) : selectBlock 0 (k+1) (push (p,s))=push (selectBlock 0 k p,s) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        simp [selectBlock,push,Nat.succ_min_succ]
    simp_rw [eq]
    rw [show selectBlock 0 k p 0=p 0 by simp [selectBlock]]

private theorem select_law {h : ℝ} (hh : 0<h) (i k j : ℕ) :
    (neutralGridLaw h (j+k+i)).map (selectBlock i k) = neutralGridLaw h k := by
  induction i with
  | zero => exact select_zero hh k j
  | succ i ih =>
    change (step h ∘ₘ neutralGridLaw h (j+k+i)).map (selectBlock (i+1) k)=neutralGridLaw h k
    rw [←ih]
    apply Measure.ext_of_lintegral
    intro f mf
    have me : Measurable (fun p => f (selectBlock (i+1) k p)) := mf.comp (meas_block (i+1) k)
    rw [lintegral_map mf (meas_block ..),Measure.lintegral_bind (step h).aemeasurable me.aemeasurable,
      lintegral_map mf (meas_block ..)]
    apply lintegral_congr
    intro p
    rw [step_integral hh p _ me]
    letI := (neutral_ground_kernel_markov hh).isProbabilityMeasure (p 0)
    have eq (s) : selectBlock (i+1) k (push (p,s))=selectBlock i k p := by
      funext a
      simp [selectBlock,push,Nat.succ_add]
    simp_rw [eq]
    simp

end UV.OpticalPairVolume
