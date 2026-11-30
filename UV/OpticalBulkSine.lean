import UV.OpticalBulkMomentum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support

/-! The real compactly supported interior normal packet of the bulk photon. -/

noncomputable section
namespace UV.OpticalBulk
open MeasureTheory Set Real UV.SectorPlane
open scoped ENNReal

/-- The ordinary, unnormalized sine integral of the zero-extended profile. -/
def sineIntegral (h : ℝ → ℝ) (u : ℝ) : ℝ := ∫ y : ℝ, h y*sin (u*y)

/-- The unitary sine-transform of the isometrically rescaled half-line packet. -/
def sineReadout (h : ℝ → ℝ) (a η : ℝ) : ℝ :=
  sqrt (2/π) * ∫ y in Ioi (0:ℝ), (sqrt a)⁻¹*h (y/a)*sin (η*y)

theorem sineReadout_scaling {h : ℝ → ℝ} (hs : ∀ y ≤ 0, h y=0) {a : ℝ} (ha : 0<a) (η : ℝ) :
    sineReadout h a η = sqrt (2/π)*sqrt a*sineIntegral h (a*η) := by
  let F := fun y => h y * sin ((a*η)*y)
  have sc : (∫ y : ℝ, F (a⁻¹*y)) = a*sineIntegral h (a*η) := by
    simpa only [sineIntegral,F,inv_inv,abs_of_pos ha,smul_eq_mul] using Measure.integral_comp_mul_left F a⁻¹
  have eqn (y : ℝ) : (sqrt a)⁻¹*h (y/a)*sin (η*y) = (sqrt a)⁻¹*F (a⁻¹*y) := by
    dsimp [F]
    rw [show a*η*(a⁻¹*y) = η*y by field_simp,div_eq_inv_mul]
    ring
  unfold sineReadout
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [hs (y/a) (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hy) ha.le)]
    simp),show (fun y => (sqrt a)⁻¹*h (y/a)*sin (η*y)) = _ from funext eqn,integral_const_mul,sc]
  rw [show a=(sqrt a)^2 from (sq_sqrt ha.le).symm]
  rw [sqrt_sq (sqrt_nonneg _)]
  field_simp

/-- One integration by parts gives enough decay; the constant comes from
the L¹ norms of the profile and of its first derivative. -/
theorem sineIntegral_decay {h : ℝ → ℝ} (hsm : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    ∃ C : ℝ, 0≤C ∧ ∀ u, (1+u^2)*(sineIntegral h u)^2 ≤ C := by
  let A := ∫ y : ℝ, ‖h y‖
  let B := ∫ y : ℝ, ‖deriv h y‖
  have hi := hsm.continuous.integrable_of_hasCompactSupport (μ:=volume) hc
  have hd := (hsm.continuous_deriv le_rfl).integrable_of_hasCompactSupport (μ:=volume) hc.deriv
  refine ⟨A^2+B^2,by positivity,?_⟩
  intro u
  let S := fun y : ℝ => sin (u*y)
  let Q := fun y : ℝ => cos (u*y)
  have cS : Continuous S := continuous_sin.comp (continuous_const.mul continuous_id)
  have cQ : Continuous Q := continuous_cos.comp (continuous_const.mul continuous_id)
  have hS := (hsm.continuous.mul cS).integrable_of_hasCompactSupport (μ:=volume) hc.mul_right
  have hQ := ((hsm.continuous_deriv le_rfl).mul cQ).integrable_of_hasCompactSupport (μ:=volume) hc.deriv.mul_right
  have lo : |sineIntegral h u| ≤ A := by
    rw [sineIntegral,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono hS.norm hi.norm
    intro y
    exact (norm_mul _ _).le.trans ((mul_le_mul_of_nonneg_left (abs_sin_le_one _) (norm_nonneg _)).trans_eq (mul_one _))
  have ibp : u*sineIntegral h u = ∫ y : ℝ, deriv h y*Q y := by
    have derivQ (y : ℝ) : HasDerivAt Q (-u*S y) y := by
      have he := ((hasDerivAt_id y).const_mul u).cos
      simpa only [S,Q,id_eq,mul_one,neg_mul,mul_neg,mul_comm] using he
    have iv : Integrable (h*(fun y => -u*S y)) := by
      apply (hsm.continuous.mul (continuous_const.mul cS)).integrable_of_hasCompactSupport hc.mul_right
    have hpre := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun y => (hsm.differentiable le_rfl y).hasDerivAt) derivQ iv hQ
      ((hsm.continuous.mul cQ).integrable_of_hasCompactSupport hc.mul_right)
    have eqn (y : ℝ) : h y*(-u*S y) = -u*(h y*S y) := by ring
    change (∫ y : ℝ, h y*(-u*S y)) = -∫ y : ℝ, deriv h y*Q y at hpre
    simp_rw [eqn] at hpre
    rw [integral_const_mul,neg_mul,neg_inj] at hpre
    exact hpre
  have high : |u*sineIntegral h u| ≤ B := by
    rw [ibp,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono hQ.norm hd.norm
    intro y
    exact (norm_mul _ _).le.trans ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (norm_nonneg _)).trans_eq (mul_one _))
  have h1 := sq_le_sq' (abs_le.mp lo).1 (abs_le.mp lo).2
  have h2 := sq_le_sq' (abs_le.mp high).1 (abs_le.mp high).2
  nlinarith only [h1,h2]

/-- Absolute value of a measured Wilson endpoint, including its charged
heat displacement and harmonic optical attenuation. -/
def sineEndpoint (h : ℝ → ℝ) (a P η : ℝ) : ℝ :=
  |a*exp (-a*P)*sineReadout h a η|

theorem sineEndpoint_bound {h : ℝ → ℝ} (hsm : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (hs : ∀ y≤0, h y=0) : ∃ D : ℝ, 0≤D ∧ ∀ {a : ℝ}, 0<a → ∀ P η,
      sineEndpoint h a P η ≤ D*sqrt (endpointSquare a P η) := by
  obtain ⟨C,hC,decay⟩ := sineIntegral_decay hsm hc
  refine ⟨sqrt ((2/π)*C),sqrt_nonneg _,?_⟩
  intro a ha P η
  have hden : 0<1+(a*η)^2 := by positivity
  have he : 0≤endpointSquare a P η := by unfold endpointSquare; positivity
  have H := decay (a*η)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
  rw [sq_abs,sineReadout_scaling hs ha]
  simp only [mul_pow,sq_sqrt (by positivity : 0≤(2/π)*C),sq_sqrt he,sq_sqrt ha.le,
    sq_sqrt (by positivity : (0:ℝ)≤2/π)]
  unfold endpointSquare
  rw [←mul_div_assoc]
  apply (le_div_iff₀ hden).mpr
  have hex : exp (-(2*a*P)) = exp (-a*P)^2 := by rw [←exp_nat_mul]; congr 1; push_cast; ring
  rw [hex]
  calc
    _ = (a^3*exp (-a*P)^2*(2/π))*((1+(a*η)^2)*(sineIntegral _ (a*η))^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left H (by positivity : 0≤a^3*exp (-a*P)^2*(2/π))).trans_eq (by ring)

/-- The actual positive bulk line assembled from two unitary sine readouts. -/
def sineLine (h : ℝ → ℝ) (δ : Fin 3 → ℝ) (a b : OrderedHopWinding → ℝ → ℝ → ℝ)
    (k : OrderedHopWinding) (η ν : ℝ) : ℝ≥0∞ :=
  let P := ‖orderedTorusMomentum δ k‖
  ENNReal.ofReal (sineEndpoint h (a k η ν) P η * sineEndpoint h (b k η ν) P η /
    (ν^2+P^2+η^2))

/-- Uniform logarithmic joint absolute bound for each physical bulk
contraction, directly from its C¹ compactly supported half-line profile.
In particular this applies to every normalized smooth interior profile. -/
theorem sine_contraction_log {h : ℝ → ℝ} (hsm : ContDiff ℝ 1 h) (hc : HasCompactSupport h)
    (hsupp : ∀ y≤0, h y=0) {d A : ℝ} (hd : 0<d) (hA : 0<A)
    (δ : Fin 3 → ℝ) (hδ : ∀ i, d≤δ i) :
    ∃ C : ℝ, 0≤C ∧ ∀ {s : ℝ}, 0<s → s≤A →
      ∀ a b : OrderedHopWinding → ℝ → ℝ → ℝ, (∀ k η ν, a k η ν ∈ Icc s A) →
        (∀ k η ν, b k η ν ∈ Icc s A) →
        cost (sineLine h δ a b) ≤ ENNReal.ofReal (C*(2+logb 2 (A/s))) := by
  obtain ⟨D,hD,vertex⟩ := sineEndpoint_bound hsm hc hsupp
  obtain ⟨B,hB,line⟩ := bulk_contraction_log hd hA δ hδ
  refine ⟨D^2*B,by positivity,?_⟩
  intro s hs hmax a b ha hb
  have bound (k : OrderedHopWinding) (η ν : ℝ) : sineLine h δ a b k η ν ≤
      ENNReal.ofReal (D^2)*bulkLine δ a b k η ν := by
    let P := ‖orderedTorusMomentum δ k‖
    have both := mul_le_mul (vertex (hs.trans_le (ha k η ν).1) P η)
      (vertex (hs.trans_le (hb k η ν).1) P η) (abs_nonneg _)
        (mul_nonneg hD (sqrt_nonneg _))
    unfold sineLine bulkLine
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact both.trans_eq (by dsimp [P]; ring)
  calc
    _ ≤ _ := cost_mono (fun k _ η ν => bound k η ν)
    _ = _ := cost_scale _ ENNReal.ofReal_ne_top _
    _ ≤ ENNReal.ofReal (D^2)*ENNReal.ofReal (B*(2+logb 2 (A/s))) :=
      mul_le_mul_left' (line hs hmax a b ha hb) _
    _ = _ := by rw [←ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]

end UV.OpticalBulk
