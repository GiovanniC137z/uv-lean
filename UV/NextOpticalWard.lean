import UV.HeatTailAndBand
import UV.ContinueTwoBandFourierLink
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The optical Ward cancellation for the filled Gaussian two-band Hamiltonian.
The seagull and pair density are computed separately. The momentum integral of
the seagull agrees with the inverse moment by integration by parts. -/

noncomputable section
namespace UV.SectorPlane.UniformOptical
open MeasureTheory Real Set
open scoped SchwartzMap RealInnerProductSpace ENNReal

variable {m σ : ℝ}

/-- The hopping multiplier as a Schwartz function of the actual spatial momentum. -/
def hop (g : ℝ) (hσ : 0<σ) : 𝓢(Spatial,ℝ) :=
  let T : Spatial ≃L[ℝ] Spatial :=
    (LinearEquiv.smulOfUnit (M:=Spatial) (Units.mk0 σ hσ.ne')).toContinuousLinearEquiv
  g • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ T GaussianSymbol.gaussian

theorem hop_value (g : ℝ) (hσ : 0<σ) (k : Spatial) :
    hop g hσ k = twoBandSpatialHop g σ k := by
  change g * exp (-‖σ • k‖^2) = _
  rw [norm_smul,Real.norm_of_nonneg hσ.le,mul_pow]
  rfl

def first (t : 𝓢(Spatial,ℝ)) (u : UnitVector Spatial) : 𝓢(Spatial,ℝ) :=
  SchwartzMap.pderivCLM ℝ u.val t

theorem first_eq (t : 𝓢(Spatial,ℝ)) (u : UnitVector Spatial) (k : Spatial) :
    first t u k = fderiv ℝ t k u.val := rfl

theorem first_value (g : ℝ) (hσ : 0<σ) (u : UnitVector Spatial) (k : Spatial) :
    first (hop g hσ) u k = -2*σ^2*⟪k,u.val⟫*twoBandSpatialHop g σ k := by
  rw [first_eq,show ⇑(hop g hσ) = twoBandSpatialHop g σ from funext (hop_value g hσ)]
  have hd := ((((hasFDerivAt_id k).norm_sq.const_mul (σ^2)).neg.exp).const_mul g)
  rw [show fderiv ℝ (twoBandSpatialHop g σ) k = _ from hd.fderiv]
  change g*(exp (-(σ^2*‖k‖^2)) * (-(σ^2*(2 • ⟪k,u.val⟫)))) = _
  rw [twoBandSpatialHop,two_smul]
  ring

def occ (m z : ℝ) := z / twoBandGap m z

theorem occ_derivative (hm : 0<m) (z : ℝ) :
    HasDerivAt (occ m) (m^2 / twoBandGap m z ^ 3) z := by
  have hE := twoBand_gap_pos hm z
  have hD : HasDerivAt (twoBandGap m) ((2*z)/(2*twoBandGap m z)) z := by
    simpa only [twoBandGap, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (((hasDerivAt_id' z).fun_pow 2).const_add (m^2)).sqrt (by positivity)
  convert (hasDerivAt_id' z).fun_div hD hE.ne' using 1
  field_simp
  nlinarith [twoBand_gap_sq m z]

variable (t : 𝓢(Spatial,ℝ)) (u : UnitVector Spatial)

private theorem product_int (f g : 𝓢(Spatial,ℝ)) :
    Integrable (fun k => f k * g k) :=
  (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) g.hasTemperateGrowth f).integrable

private theorem inv_energy_int (hm : 0<m) {f : Spatial → ℝ} (hi : Integrable f) (n : ℕ) :
    Integrable (fun k => f k / twoBandGap m (t k)^n) := by
  have c : Continuous (fun k => twoBandGap m (t k)^n) :=
    ((continuous_twoBandGap _).comp t.continuous).pow _
  refine (hi.norm.div_const (m^n)).mono' ?_ ?_
  · simp only [div_eq_mul_inv]
    exact hi.aestronglyMeasurable.mul c.measurable.inv.aestronglyMeasurable
  filter_upwards with k
  rw [norm_div,Real.norm_of_nonneg (pow_nonneg (twoBand_gap_pos hm (t k)).le _)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (pow_le_pow_left₀ hm.le (twoBand_mass_le_gap hm _) _)

theorem occ_ibp (hm : 0<m) :
    Integrable (fun k => occ m (t k) * first (first t u) u k) ∧
    (∫ k, occ m (t k) * first (first t u) u k) =
      -(∫ k, m^2 * (first t u k)^2 / twoBandGap m (t k)^3) := by
  let F := occ m ∘ t
  have hd (k : Spatial) : HasFDerivAt F ((m^2/twoBandGap m (t k)^3) • fderiv ℝ t k) k :=
    (occ_derivative hm _).comp_hasFDerivAt _ t.differentiableAt.hasFDerivAt
  have hg (f : 𝓢(Spatial,ℝ)) : Integrable (fun k => F k * f k) := by
    apply (inv_energy_int t hm (product_int t f) 1).congr
    filter_upwards with k
    simp only [F,Function.comp_apply,occ,pow_one]
    ring
  have eq : (fun k => fderiv ℝ F k u.val * first t u k) =
      fun k => m^2 * (first t u k)^2 / twoBandGap m (t k)^3 := by
    funext k
    rw [(hd k).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,first_eq]
    ring
  have ha : Integrable (fun k => fderiv ℝ F k u.val * first t u k) := by
    rw [eq]
    simpa only [sq (first t u _)] using inv_energy_int t hm
      ((product_int (first t u) (first t u)).const_mul (m^2)) 3
  refine ⟨hg _,?_⟩
  have A := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := F) (g := ⇑(first t u)) (v := u.val) ha
    (by simpa only [first_eq (first t u) u] using hg (first (first t u) u))
    (hg _) (fun k => (hd k).differentiableAt) (fun _ => (first t u).differentiableAt)
  rw [eq] at A
  exact A


/-- Squared transition matrix element in the unit direction u. -/
def weight (m q : ℝ) (k : Spatial) : ℝ :=
  q^2 * (first t u k)^2 * m^2 / twoBandGap m (t k)^2

theorem weight_trace (hm : 0<m) (q : ℝ) (k : Spatial) :
    let J := uniformBandCurrent q (first t u k)
    (twoBandProjector false m (t k) * J * twoBandProjector true m (t k) * J).trace =
      (weight t u m q k : ℂ) := uniform_band_weight hm q _ _

/-- Momentum density of the pair law, including the two time orderings. -/
def pairDensity (m q : ℝ) (k : Spatial) : ℝ :=
  4*twoBandGap m (t k)*weight t u m q k / (2*π)^3

def excitation (m : ℝ) (k : Spatial) := 4*twoBandGap m (t k)^2

def pairMeasure (m q : ℝ) : Measure ℝ :=
  (volume.withDensity (fun k => ENNReal.ofReal (pairDensity t u m q k))).map (excitation t m)

/-- Direct contact of the occupied band, without using the pair measure. -/
def seagull (m q : ℝ) :=
  -q^2 / (2*π)^3 * ∫ k, occ m (t k) * first (first t u) u k

variable (q : ℝ)

theorem pair_density_nonneg (m : ℝ) (k : Spatial) : 0 ≤ pairDensity t u m q k := by
  unfold pairDensity weight twoBandGap
  positivity

theorem pair_density_continuous (hm : 0<m) : Continuous (pairDensity t u m q) := by
  have c : Continuous (fun k => twoBandGap m (t k)) := (continuous_twoBandGap _).comp t.continuous
  have d : Continuous (fun k => weight t u m q k) := by
    exact (((continuous_const.mul ((first t u).continuous.pow 2)).mul continuous_const).div
      (c.pow 2) (fun k => pow_ne_zero _ (twoBand_gap_pos hm _).ne'))
  exact ((continuous_const.mul c).mul d).div_const _

theorem pair_density_int (hm : 0<m) : Integrable (pairDensity t u m q) := by
  have hi := inv_energy_int t hm (product_int (first t u) (first t u)) 1
  apply (hi.const_mul (4*q^2*m^2/(2*π)^3)).congr
  filter_upwards with k
  have h := twoBand_gap_pos hm (t k)
  unfold pairDensity weight
  field_simp

theorem pair_finite (hm : 0<m) : IsFiniteMeasure (pairMeasure t u m q) := by
  haveI := isFiniteMeasure_withDensity_ofReal (pair_density_int t u q hm).2
  exact Measure.isFiniteMeasure_map _ _

theorem pair_integral (hm : 0<m) {F : ℝ → ℝ} (mF : Measurable F) :
    (∫ s, F s ∂pairMeasure t u m q) =
      ∫ k, pairDensity t u m q k * F (excitation t m k) := by
  have me : Measurable (excitation t m) :=
    (continuous_const.mul (((continuous_twoBandGap _).comp t.continuous).pow 2)).measurable
  rw [pairMeasure, integral_map me.aemeasurable mF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (pair_density_continuous t u q hm).measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pair_density_nonneg t u q m _),smul_eq_mul]

theorem pair_gap (m : ℝ) : ∀ᵐ s ∂pairMeasure t u m q, 4*m^2 ≤ s := by
  have me : Measurable (excitation t m) :=
    (continuous_const.mul (((continuous_twoBandGap _).comp t.continuous).pow 2)).measurable
  apply (ae_map_iff me.aemeasurable (measurableSet_le measurable_const measurable_id)).2
  filter_upwards with k
  change 4*m^2 ≤ 4*twoBandGap m (t k)^2
  rw [twoBand_gap_sq]
  nlinarith [sq_nonneg (t k)]

theorem seagull_sum_rule (hm : 0<m) :
    seagull t u m q = ∫ s, 1/s ∂pairMeasure t u m q := by
  rw [pair_integral t u q hm (by fun_prop),seagull,(occ_ibp t u hm).2,
    mul_neg,←neg_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with k
  have h := twoBand_gap_pos hm (t k)
  unfold pairDensity weight excitation
  field_simp


theorem stieltjes_int (hm : 0<m) {x : ℝ} (hx : 0≤x) :
    Integrable (fun s => 1/(x+s)) (pairMeasure t u m q) := by
  haveI := pair_finite t u q hm
  refine (integrable_const (1/(4*m^2))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [pair_gap t u q m] with s hs
  have hp : 0<s := by nlinarith
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem subtracted_int (hm : 0<m) {x : ℝ} (hx : 0≤x) :
    Integrable (fun s => 1/(s*(x+s))) (pairMeasure t u m q) := by
  haveI := pair_finite t u q hm
  refine (integrable_const (1/((4*m^2)*(4*m^2)))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [pair_gap t u q m] with s hs
  have hp : 0<s := by nlinarith
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hs (by linarith) (by positivity) hp.le)

def proper (m q x : ℝ) :=
  seagull t u m q - ∫ s, 1/(x+s) ∂pairMeasure t u m q

/-- Exact cancellation for arbitrary real Schwartz hopping under a positive mass gap. -/
theorem ward (hm : 0<m) {x : ℝ} (hx : 0≤x) :
    proper t u m q x = x * ∫ s, 1/(s*(x+s)) ∂pairMeasure t u m q := by
  have hi : Integrable (fun s => 1/s) (pairMeasure t u m q) := by
    simpa only [zero_add] using stieltjes_int t u q hm (le_refl 0)
  rw [proper,seagull_sum_rule t u q hm,←integral_sub hi (stieltjes_int t u q hm hx),
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [pair_gap t u q m] with s hs
  have hp : 0<s := by nlinarith
  field_simp
  ring

theorem static (hm : 0<m) : proper t u m q 0 = 0 := by
  rw [ward t u q hm le_rfl,zero_mul]

/-- The density at k=u is strictly positive whenever the physical coupling qg is nonzero. -/
theorem pair_nonzero (hm : 0<m) (hσ : 0<σ) {g : ℝ} (hg : q*g≠0) :
    pairMeasure (hop g hσ) u m q ≠ 0 := by
  let t₀ := hop g hσ
  have hd : first t₀ u u.val ≠ 0 := by
    rw [show t₀ = hop g hσ from rfl, first_value, real_inner_self_eq_norm_sq,
      u.property,twoBandSpatialHop]
    have gn := right_ne_zero_of_mul hg
    positivity
  have hp : pairDensity t₀ u m q u.val ≠ 0 := by
    have hq := left_ne_zero_of_mul hg
    have hE := twoBand_gap_pos hm (t₀ u.val)
    unfold pairDensity weight
    positivity
  have hi := integral_pos_of_integrable_nonneg_nonzero
    (pair_density_continuous t₀ u q hm) (pair_density_int t₀ u q hm)
    (pair_density_nonneg t₀ u q m) hp
  have e := pair_integral t₀ u q hm (F := fun _ => 1) measurable_const
  intro hz
  change pairMeasure t₀ u m q = 0 at hz
  rw [hz] at e
  simp only [integral_zero_measure,mul_one] at e
  exact hi.ne e

theorem optical_ward (hm : 0<m) (hσ : 0<σ) (g : ℝ) {x : ℝ} (hx : 0≤x) :
    let t₀ := hop g hσ
    let ρ := pairMeasure t₀ u m q
    IsFiniteMeasure ρ ∧ (q*g≠0 → ρ≠0) ∧ (∀ᵐ s ∂ρ, 4*m^2≤s) ∧
      Integrable (fun k => occ m (t₀ k) * first (first t₀ u) u k) ∧
      Integrable (fun s => 1/(x+s)) ρ ∧ Integrable (fun s => 1/(s*(x+s))) ρ ∧
      seagull t₀ u m q = (∫ s,1/s ∂ρ) ∧
      proper t₀ u m q x = x * (∫ s,1/(s*(x+s)) ∂ρ) ∧ proper t₀ u m q 0 = 0 := by
  intro t₀ ρ
  exact ⟨pair_finite t₀ u q hm,pair_nonzero u q hm hσ,pair_gap t₀ u q m,
    (occ_ibp t₀ u hm).1,stieltjes_int t₀ u q hm hx,subtracted_int t₀ u q hm hx,
    seagull_sum_rule t₀ u q hm,ward t₀ u q hm hx,static t₀ u q hm⟩

end UV.SectorPlane.UniformOptical
