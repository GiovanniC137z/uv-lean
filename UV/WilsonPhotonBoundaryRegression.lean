import UV.ContinueWilsonVisitBoundaryTransfer
import UV.WilsonPhotonLaw

/-! Regression of a fixed nonzero transverse boundary mode on the
visited mode at the same positive return depth. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Real Set Filter
open scoped Topology

/-- The covariance left after conditioning on the visited mode is
positive. The two visits and the boundary transfer use the same depth. -/
theorem boundary_transfer_square {L z : ℝ} (hL : 0<L) (hz : 0<z) :
    wilsonBoundaryTransfer L z ^ 2 ≤ wilsonVisitFactor L z := by
  let D := fun x : ℝ => 2*x-3+4*exp (-x)-exp (-x)^2
  have d (x : ℝ) : HasDerivAt D (2*(1-exp (-x))^2) x := by
    have E := ((hasDerivAt_id x).neg).exp
    convert (((((hasDerivAt_id x).const_mul 2).sub_const 3).add (E.const_mul 4)).sub (E.pow 2)) using 1
    dsimp; ring
  have mono := monotone_of_deriv_nonneg (f:=D) (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv.symm ▸ mul_nonneg (by norm_num : 0≤(2:ℝ)) (sq_nonneg _))
  have pos := mono (mul_pos hL hz).le
  rw [wilson_boundary_transfer_formula hL hz,wilsonVisitFactor,if_neg hL.ne',wilson_visit_closed_form hL hz,div_pow,
    div_le_div_iff_of_pos_right (sq_pos_of_pos (mul_pos hL hz))]
  simp only [D,mul_zero,neg_zero,exp_zero,one_pow] at pos
  linarith only [pos]

def boundaryRegression (L : VisitDepth) (z : ℝ) := wilsonBoundaryTransfer L z/√(wilsonVisitFactor L z)
def boundaryComplement (L : VisitDepth) (z : ℝ) := √(1-boundaryRegression L z^2)

theorem boundary_regression_law (L : VisitDepth) {z : ℝ} (hz : 0<z) :
    let r := boundaryRegression L z
    let b := boundaryComplement L z
    0≤r ∧ r≤1 ∧ 0≤b ∧ b≤1 ∧ r^2+b^2=1 ∧
    r*√(wilsonVisitFactor L z)=wilsonBoundaryTransfer L z := by
  intro r b
  have pos : 0<wilsonVisitFactor L z := by
    rw [wilsonVisitFactor,if_neg L.2.ne']
    exact (exp_pos _).trans_le (wilson_visit_range L.2 hz.le).1
  have tr : 0≤wilsonBoundaryTransfer L z := (exp_pos _).le.trans (wilson_boundary_transfer_range L.2.le hz.le).1
  have r0 : 0≤r := div_nonneg tr (sqrt_nonneg _)
  have one : r^2≤1 := by
    rw [show r^2=(wilsonBoundaryTransfer L z)^2/wilsonVisitFactor L z by simp [r,boundaryRegression,div_pow,sq_sqrt pos.le],
      div_le_one pos]
    exact boundary_transfer_square L.2 hz
  have b0 : 0≤b := sqrt_nonneg _
  have bs : b^2=1-r^2 := sq_sqrt (sub_nonneg.mpr one)
  refine ⟨r0,?_,b0,?_,by linarith,div_mul_cancel₀ _ (sqrt_pos.mpr pos).ne'⟩ <;> nlinarith only [one,bs,sq_nonneg r,r0,b0]

theorem boundary_regression_measurable {z : ℝ} (hz : 0<z) :
    Measurable (fun L => boundaryRegression L z) ∧ Measurable (fun L => boundaryComplement L z) := by
  have transfer : Measurable (fun L : VisitDepth => wilsonBoundaryTransfer L z) := by
    simp only [wilson_boundary_transfer_formula (Subtype.property _) hz]
    fun_prop
  have visit : Measurable (fun L : VisitDepth => wilsonVisitFactor L z) := by
    have eq (L : VisitDepth) : wilsonVisitFactor L z=2*((L:ℝ)*z-1+exp (-((L:ℝ)*z)))/((L:ℝ)*z)^2 := by
      rw [wilsonVisitFactor,if_neg L.2.ne',wilson_visit_closed_form L.2 hz]
    simp only [eq]
    fun_prop
  have r : Measurable (fun L => boundaryRegression L z) := transfer.div (continuous_sqrt.measurable.comp visit)
  exact ⟨r,continuous_sqrt.measurable.comp (measurable_const.sub (r.pow_const 2))⟩

end UV.WilsonCharge
