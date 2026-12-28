import UV.PairDiracRepairRows

/-! Cauchy–Schwarz for a real carrier seam. The exposed end of a chain remains square-integrable after each subsequent seam. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

theorem paid_square {f : ℝ → ℝ} {B : ℝ} (h : Paid f B) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mpr ?_
  simpa only [Real.norm_of_nonneg (h.2.1 _)] using h.2.2.1

theorem paid_mul {f g : ℝ → ℝ} {B C : ℝ} (hf : Paid f B) (hg : Paid g C) :
    Integrable (fun x => f x*g x) ∧ (∫ x,f x*g x) ≤ B*C := by
  have h₁ := paid_square hf
  have h₂ := paid_square hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all volume hf.2.1) (ae_of_all volume hg.2.1)
    (by simpa using h₁) (by simpa using h₂)
  simp only [rpow_two,←sqrt_eq_rpow] at h
  exact ⟨h₁.integrable_mul h₂,h.trans (mul_le_mul hf.2.2.2 hg.2.2.2
    (sqrt_nonneg _) ((sqrt_nonneg _).trans hf.2.2.2))⟩

theorem paid_row {T : ℝ} (ht : 0≤T) (A : Edge) (u : ℝ) :
    Paid (fun v => ‖port T A u v‖) (rowSize T A u) :=
  ⟨((port_meas T A).comp (measurable_const.prodMk measurable_id)).norm,
    fun _ => norm_nonneg _,(port_reverse T ht A u).1,le_rfl⟩

theorem paid_col {T : ℝ} (ht : 0≤T) (A : Edge) (v : ℝ) :
    Paid (fun u => ‖port T A u v‖) (colSize T A v) :=
  ⟨((port_meas T A).comp (measurable_id.prodMk measurable_const)).norm,
    fun _ => norm_nonneg _,(port_sq T ht A v).1,le_rfl⟩

theorem row_col {T : ℝ} (ht : 0≤T) (A B : Edge) (u v : ℝ) :
    Integrable (fun w => port T A u w * port T B w v) ∧
    (∫ w, ‖port T A u w * port T B w v‖) ≤ rowSize T A u * colSize T B v := by
  obtain ⟨hi,h⟩ := paid_mul (paid_row ht A u) (paid_col ht B v)
  refine ⟨?_,by simpa only [norm_mul] using h⟩
  refine hi.mono' ?_ (ae_of_all _ fun w => (norm_mul _ _).le)
  exact (((port_meas T A).comp (measurable_const.prodMk measurable_id)).mul
    ((port_meas T B).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable

end UV.FixedShell
