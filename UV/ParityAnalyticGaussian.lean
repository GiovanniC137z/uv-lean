import UV.ParityAnalyticSection

/-! The spin and orbital integrations use the same transverse unit
vector. The integrand is nonnegative before sewing opposite marks.
After the charged momentum integral, the remaining density is
continuous on the whole closed insertion interval. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open UV.SectorPlane
open scoped RealInnerProductSpace
variable (Q : ScalarMomentum) (u : UnitVector ScalarMomentum)
  (hQ : ⟪u.val,Q⟫=0) {t : ℝ} (ht : 0<t)
include ht

theorem contact_trace :
    Integrable (seagull Q t) ∧ (∫ k,seagull Q t k)=8*(Real.pi^2/t^2) := by
  let g := fun k : ScalarMomentum => Real.exp (-t*‖k‖^2)
  have hi : Integrable g := scalar_gaussian_integrable ht
  have hj : Integrable (fun k => g (k+Q)) :=
    (measurePreserving_add_right volume Q).integrable_comp_of_integrable hi
  refine ⟨(hi.add hj).mul_const 4,?_⟩
  change (∫ k,(g k+g (k+Q))*4)=_
  rw [integral_mul_const,integral_add hi hj,integral_add_right_eq_self g]
  dsimp only [g]
  rw [scalar_gaussian_integral ht]
  ring

include hQ

theorem separated_value (s : ℝ) :
    Integrable (fun k => separated Q u t k s) ∧
    (∫ k,separated Q u t k s)=4*(2/t+‖Q‖^2)*(Real.pi^2/t^2)*
      Real.exp (-(t*‖Q‖^2)*(s*(1-s))) := by
  have hi : Integrable (portalHeatLeg t s Q) :=
    two_line_gaussian_integrable (by linarith : 0<t*(1-s)+t*s) Q
  have hj : Integrable (fun k => (2*⟪u.val,k⟫)^2*portalHeatLeg t s Q k) := by
    apply Integrable.of_integral_ne_zero
    rw [portal_gaussian_orbital ht _ _ _ hQ,portal_gaussian_spin ht]
    positivity
  have he (k) : separated Q u t k s=4*((2*⟪u.val,k⟫)^2*portalHeatLeg t s Q k+
      ‖Q‖^2*portalHeatLeg t s Q k) := by rw [separated]; ring
  simp_rw [he]
  refine ⟨(hj.add (hi.const_mul (‖Q‖^2))).const_mul 4,?_⟩
  rw [integral_const_mul,integral_add hj (hi.const_mul _),integral_const_mul,
    portal_gaussian_orbital ht _ _ _ hQ,portal_gaussian_spin ht]
  ring

theorem separated_joint :
    Integrable (fun p : ScalarMomentum×ℝ => separated Q u t p.1 p.2)
      (volume.prod (volume.restrict (Ioc 0 1))) := by
  have hm : Continuous (fun p : ScalarMomentum×ℝ => separated Q u t p.1 p.2) := by
    unfold separated portalHeatLeg;fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨.of_forall fun s => (separated_value Q u hQ ht s).1,?_⟩
  have hp (k s) : ‖separated Q u t k s‖=separated Q u t k s :=
    Real.norm_of_nonneg (by unfold separated portalHeatLeg;positivity)
  simp_rw [hp,fun s => (separated_value Q u hQ ht s).2]
  exact (show Continuous (fun s : ℝ => 4*(2/t+‖Q‖^2)*(Real.pi^2/t^2)*
      Real.exp (-(t*‖Q‖^2)*(s*(1-s)))) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

end UV.ParityFinish
