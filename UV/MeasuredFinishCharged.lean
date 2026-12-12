import UV.MeasuredFinishHeat
import UV.LocalFinishCharged

/-! Lift the unweighted direct and iterated Dirac variations to the
same duration law on both ends of the action. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real LocalLaws SectorPlane
open scoped RealInnerProductSpace

private def measuredTerm (s a : ℝ) (p : ℕ) (X x t : ℝ) :=
  betaParameter x*(heatWeight a p t * exp (-(t*(s+betaParameter x*X)))/t)

theorem measured_int {a s X : ℝ} {p : ℕ} (ha : 0<a) (hp : 0<p) (hs : 0<s) (hX : 0≤X) :
    Integrable (Function.uncurry (measuredTerm s a p X)) parameterLaw := by
  refine ((budget_integrable hs 0).div_const a).mono'
    (by unfold Function.uncurry measuredTerm betaParameter heatWeight; exact
      (by fun_prop : Measurable _).aestronglyMeasurable) ?_
  filter_upwards [parameter_support] with u hu
  have ht := hu.2
  have hb := beta_bounds hu.1
  have hp' := hb.1
  have hw := heat_weight_bounds ha hp ht
  have hw' := hw.1
  have he : exp (-(s+betaParameter u.1*X)*u.2) ≤ exp (-(s/2)*u.2) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by nlinarith) ht.le)
  dsimp only [Function.uncurry,measuredTerm,jetBudget]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_zero,one_mul,
    mul_comm u.2 (s+_),←neg_mul]
  apply (mul_le_of_le_one_left (by positivity) hb.2).trans
  calc
    _ ≤ (u.2/a)*exp (-(s/2)*u.2)/u.2 :=
      div_le_div_of_nonneg_right (mul_le_mul hw.2.2 he (by positivity) (by positivity)) ht.le
    _ = _ := by field_simp

theorem measured_maxwell {a s : ℝ} {p : ℕ} (ha : 0<a) (hp : 0<p) (hs : 0<s)
    (e : ℝ) (Q : ScalarMomentum) (hq : Q≠0) (u : UnitVector ScalarMomentum)
    (hQ : ⟪u.val,Q⟫=0) :
    (∫ t in Ioi (0:ℝ), e^2*heatWeight a p t * exp (-(s*t))/t *
        (t * portalActionHeat 0 1 t Q u / (portalEuclidean 1 (‖Q‖^2))^2)) =
      recordResponse s e a p (‖Q‖^2) := by
  let X := ‖Q‖^2
  have hx : 0<X := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have eq : recordResponse s e a p X =
      e^2/(2*π^2) * (∫ x in Ioc (0:ℝ) 1, ∫ t in Ioi (0:ℝ),measuredTerm s a p X x t) := by
    unfold recordResponse measuredTerm
    simp_rw [integral_const_mul]
  rw [eq,integral_integral_swap (f:=measuredTerm s a p X) (measured_int ha hp hs hx.le),
    ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [charged_trace ht Q hq u hQ,current_trace ht,
    intervalIntegral.integral_of_le zero_le_one,←integral_const_mul,←integral_div,
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [measuredTerm,betaParameter,arc,X]
  unfold X at hx
  rw [mul_add,neg_add,exp_add,mul_comm s t]
  field_simp

theorem conjugate_open {ι : Type*} [DecidableEq ι] [Fintype ι]
    (G P : Matrix ι ι ℂ) (hP : IsUnit P.det)
    (hc : G*P=P*G) :
    P * (G*(P*P))⁻¹ * P = G⁻¹ := by
  rw [←mul_assoc G P P,hc,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    ←mul_assoc P P⁻¹,Matrix.mul_nonsing_inv _ hP,one_mul,mul_assoc,Matrix.nonsing_inv_mul _ hP,mul_one]

end UV.MeasuredFinish
