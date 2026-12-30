import UV.RootGammaLimit

/-! Normalized returns, genuine radial events and their monotonicity. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.RootVisits
open UV.VerifyVisitCodimension

theorem normalized_links (n : ℕ) {t : ℝ} (ht : 0 < t) (y : NormalCoordinates n) :
    normalHalfLink n t y * normalHalfLink n t y =
    (4*π*t)^(-((n:ℝ)+1)/2) * ((π*t)^(-((n:ℝ)+1)/2)*exp (-(‖y‖^2/t))) := by
  rw [two_normal_half_links n ht, ←mul_assoc,←mul_rpow (by positivity) (by positivity),
    show 4*π*t*(π*t)=(2*π*t)^2 by ring,←rpow_natCast_mul (by positivity) 2,
    show (↑(2:ℕ):ℝ)*(-((n:ℝ)+1)/2) = -((n:ℝ)+1) by push_cast;ring,
    rpow_neg (by positivity),←Nat.cast_succ,rpow_natCast,neg_div]

theorem full_probability {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    probability n t 0 = 1 := by
  have ha : 0 < (n:ℝ)/2 := by positivity
  have e : upperIncompleteGamma ((n:ℝ)/2) 0 = Gamma ((n:ℝ)/2) := by
    rw [upperIncompleteGamma,Gamma_eq_integral ha]
    simp [mul_comm]
  rw [midpoint_tail hn le_rfl ht,e,div_self (Gamma_pos_of_pos ha).ne']

theorem radial_probability {n : ℕ} (hn : 0 < n) {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) :
    (∫ y : EuclideanSpace ℝ (Fin n) in {y | h ≤ ‖y‖},
        (π*t)^(-(n:ℝ)/2) * exp (-(‖y‖^2/t))) =
    upperIncompleteGamma ((n:ℝ)/2) (h^2/t) / Gamma ((n:ℝ)/2) := by
  rw [←midpoint_tail hn (by positivity) ht,probability,
    ←integral_indicator (show MeasurableSet {y : EuclideanSpace ℝ (Fin n) | h ≤ ‖y‖} from measurableSet_le measurable_const measurable_id.norm)]
  congr 1
  ext y
  simp [indicator,cut,div_le_div_iff_of_pos_right ht,sq_le_sq₀ hh (norm_nonneg y),mul_ite]

theorem probability_antitone {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    Antitone (probability n t) := by
  let f := fun y : EuclideanSpace ℝ (Fin n) => (π*t)^(-(n:ℝ)/2)*cut 0 (‖y‖^2/t)
  have hf : Integrable f := by
    by_contra h
    have e := full_probability hn ht
    change (∫ y, f y) = 1 at e
    rw [integral_undef h] at e
    exact zero_ne_one e
  intro x z hx
  have hsub : {y : EuclideanSpace ℝ (Fin n) | z ≤ ‖y‖^2/t} ⊆ {y | x ≤ ‖y‖^2/t} :=
    fun _ hy => le_trans hx hy
  have e (a : ℝ) : probability n t a = ∫ y in {y | a ≤ ‖y‖^2/t}, f y := by
    rw [probability,←integral_indicator (show MeasurableSet {y : EuclideanSpace ℝ (Fin n) | a ≤ ‖y‖^2/t} from
        measurableSet_le measurable_const (by fun_prop))]
    congr 1
    ext y
    simp [f,cut,indicator,show 0 ≤ ‖y‖^2/t by positivity,mul_ite]
  rw [e z,e x]
  refine setIntegral_mono_set hf.integrableOn ?_ (Filter.Eventually.of_forall hsub)
  exact Filter.Eventually.of_forall fun y => by
    simp only [f,cut,if_pos (show 0 ≤ ‖y‖^2/t by positivity)]
    positivity

end UV.RootVisits
