import UV.MovingGaussModes
import UV.Convergence

/-! The moving readout of a general torus gauge parameter from its actual
bounded Fourier coefficients. A positive width gives all the derivative
majorants, including for gauges with no assumed derivative bounds. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace UV.MovingGauss
open UV.SectorPlane

def poissonModeRadius (δ : Fin 3 → ℝ) (k : NonzeroMode) := ‖orderedTorusMomentum δ k.val‖

theorem damped_torus_moments {δ : Fin 3 → ℝ} {d a : ℝ} (hd : 0<d)
    (hδ : ∀ i, d ≤ δ i) (ha : 0<a) (n : ℕ) :
    Summable (fun k : NonzeroMode => (poissonModeRadius δ k)^n * Real.exp (-(a*poissonModeRadius δ k))) := by
  let C : ℝ := (n+2).factorial/(a/2)^(n+2)
  apply ((coulomb_terms hd hδ (show 0<a/4 by positivity)).mul_left C).of_nonneg_of_le
  · intro k
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  · intro k
    let p := poissonModeRadius δ k
    have hp : 0<p := hd.trans_le (ordered_torus_gap hd hδ k.property)
    have h := UV.pow_mul_exp_neg_le (half_pos ha) hp.le (n+2)
    change p^n*Real.exp (-(a*p)) ≤ C*(Real.exp (-(2*(a/4)*p))/p^2)
    calc
      _ = (p^(n+2)*Real.exp (-((a/2)*p)))*(Real.exp (-(2*(a/4)*p))/p^2) := by
        rw [mul_div_assoc', mul_assoc (p^(n+2)), ←Real.exp_add]
        rw [show -(a/2*p) + -(2*(a/4)*p) = -(a*p) by ring]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- Every integrable spatial gauge potential has bounded Fourier coefficients;
here μ is the spatial cell measure in whichever Haar normalization is in use. -/
def gaugeCoefficient (μ : Measure Spatial) (χ : Spatial → ℝ) (p : Spatial) : ℂ :=
  ∫ x, (χ x:ℂ)*phase (⟪p,x⟫_ℝ) ∂μ

theorem gaugeCoefficient_bound (μ : Measure Spatial) (χ : Spatial → ℝ) (p : Spatial) :
    ‖gaugeCoefficient μ χ p‖ ≤ ∫ x, |χ x| ∂μ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp

/-- The harmonic mode is removed; the negative exponential uses the same
momentum and normal readout as Maxwell Gauss and the spatial Wilson hop. -/
def poissonReadout (δ : Fin 3 → ℝ) (χ : NonzeroMode → ℂ) (x : Spatial) (a : ℝ) : ℝ :=
  ∑' k : NonzeroMode, measuredCharacter a (orderedTorusMomentum δ k.val) x (χ k)

theorem poissonReadout_derivative {δ : Fin 3 → ℝ} {d a B : ℝ} (hd : 0<d)
    (hδ : ∀ i, d ≤ δ i) (ha : 0<a) {χ : NonzeroMode → ℂ} (hB : ∀ k, ‖χ k‖ ≤ B) (x : Spatial) :
    HasDerivAt (poissonReadout δ χ x)
      (∑' k, -poissonModeRadius δ k * measuredCharacter a (orderedTorusMomentum δ k.val) x (χ k)) a := by
  let p := poissonModeRadius δ
  let g (k : NonzeroMode) := ((χ k)*phase (-⟪orderedTorusMomentum δ k.val,x⟫_ℝ)).re
  have hp k : 0 ≤ p k := norm_nonneg _
  have hg k : |g k| ≤ B := (Complex.abs_re_le_norm _).trans (by simpa using hB k)
  let F (k : NonzeroMode) (b : ℝ) := Real.exp (-b*p k)*g k
  let D (k : NonzeroMode) (b : ℝ) := -(p k)*F k b
  have der k b : HasDerivAt (F k) (D k b) b := by
    simpa only [F,D,Pi.neg_apply,id_eq,neg_mul,one_mul,mul_assoc,mul_left_comm,mul_comm] using
      ((((hasDerivAt_id b).neg.mul_const (p k)).exp).mul_const (g k))
  have val : Summable (fun k => F k a) := by
    have H := ((damped_torus_moments hd hδ ha 0).mul_right B)
    apply H.of_norm_bounded
    intro k
    simp only [F,Real.norm_eq_abs, abs_mul, neg_mul, Real.abs_exp, pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (Real.exp_pos _).le
  have bd k b (hb : b ∈ Ioi (a/2)) : ‖D k b‖ ≤ (p k)^1*Real.exp (-(a/2*p k))*B := by
    have hb' : a/2<b := hb
    have hE : Real.exp (-(b*p k)) ≤ Real.exp (-(a/2*p k)) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hb'.le (hp k)])
    simp only [D,F,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (hp k),Real.abs_exp,pow_one,mul_assoc,neg_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hE (hg k) (abs_nonneg _) (Real.exp_pos _).le) (hp k)
  have H := hasDerivAt_tsum_of_isPreconnected ((damped_torus_moments hd hδ (half_pos ha) 1).mul_right B)
    isOpen_Ioi isPreconnected_Ioi (fun k b _ => der k b) bd (by exact half_lt_self ha) val (by exact half_lt_self ha)
  exact H

/-- The Fourier representation of the same Poisson-measured longitudinal
field differentiated along the lifted spatial hop. -/
def poissonChordGradient (δ : Fin 3 → ℝ) (χ : NonzeroMode → ℂ) (a : ℝ) (x v : Spatial) (t : ℝ) :=
  ∑' k : NonzeroMode, let p := orderedTorusMomentum δ k.val;
    Real.exp (-a*‖p‖) * (χ k * phase (-⟪p,x+t • v⟫_ℝ) * (((-⟪p,v⟫_ℝ : ℝ):ℂ)*Complex.I)).re

theorem poisson_chord_gradient {δ : Fin 3 → ℝ} {d a B : ℝ} (hd : 0<d)
    (hδ : ∀ i, d ≤ δ i) (ha : 0<a) {χ : NonzeroMode → ℂ} (hB : ∀ k, ‖χ k‖ ≤ B) (x v : Spatial) :
    Continuous (poissonChordGradient δ χ a x v) ∧ ∀ t : ℝ,
    HasDerivAt (fun s => poissonReadout δ χ (x+s • v) a) (poissonChordGradient δ χ a x v t) t := by
  let p (k : NonzeroMode) := orderedTorusMomentum δ k.val
  let F (k : NonzeroMode) (s : ℝ) := measuredCharacter a (p k) (x+s • v) (χ k)
  let D (k : NonzeroMode) (s : ℝ) := Real.exp (-a*‖p k‖) *
    (χ k*phase (-⟪p k,x + s • v⟫_ℝ)*(((-⟪p k,v⟫_ℝ : ℝ):ℂ)*Complex.I)).re
  have der (k : NonzeroMode) (t : ℝ) : HasDerivAt (F k) (D k t) t := by
    have hj : HasDerivAt (fun s : ℝ => -⟪p k,x+s • v⟫_ℝ) (-⟪p k,v⟫_ℝ) t := by
      simp_rw [inner_add_right, real_inner_smul_right]
      simpa only [Pi.neg_apply,id_eq,one_mul] using (((hasDerivAt_id t).mul_const ⟪p k,v⟫_ℝ).const_add ⟪p k,x⟫_ℝ).neg
    have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((phase_deriv hj).const_mul (χ k))
    simpa only [F,D,measuredCharacter,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc] using H.const_mul (Real.exp (-a*‖p k‖))
  let A (k : NonzeroMode) := (poissonModeRadius δ k)^1*Real.exp (-(a*poissonModeRadius δ k))*(B*‖v‖)
  have hs := (damped_torus_moments hd hδ ha 1).mul_right (B*‖v‖)
  have bound k t : ‖D k t‖ ≤ A k := by
    let z := χ k * phase (-⟪p k,x+t • v⟫_ℝ)*(((-⟪p k,v⟫_ℝ : ℝ):ℂ)*Complex.I)
    have hz : ‖z‖ ≤ B*(‖p k‖*‖v‖) := by
      simp only [z,norm_mul,phase_norm,mul_one,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_neg]
      exact mul_le_mul (hB _) (abs_real_inner_le_norm _ _) (abs_nonneg _) ((norm_nonneg _).trans (hB k))
    change |Real.exp _ * z.re| ≤ _
    rw [abs_mul,Real.abs_exp]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hz) (Real.exp_pos _).le).trans_eq ?_
    dsimp only [A,p,poissonModeRadius,pow_one]
    rw [neg_mul]; ring
  have val : Summable (fun k => F k 0) := by
    apply ((damped_torus_moments hd hδ ha 0).mul_right B).of_norm_bounded
    intro k
    change |Real.exp _ * _| ≤ _
    rw [abs_mul,Real.abs_exp]
    simp only [pow_zero,one_mul,←neg_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by simpa using hB k)) (Real.exp_pos _).le
  constructor
  · apply continuous_tsum (u:=A) (fun k => (show Continuous (D k) by unfold D phase; fun_prop)) hs bound
  · exact hasDerivAt_tsum hs der bound val

theorem measured_wilson_gradient_endpoint {δ : Fin 3 → ℝ} {d a B : ℝ} (hd : 0<d)
    (hδ : ∀ i, d ≤ δ i) (ha : 0<a) {χ : NonzeroMode → ℂ} (hB : ∀ k, ‖χ k‖ ≤ B)
    (e field : ℝ) (x v : Spatial) :
    phase (e * (field + ∫ t in (0:ℝ)..1, poissonChordGradient δ χ a x v t)) =
      phase (e*poissonReadout δ χ (x+v) a) * phase (e*field) * phase (-(e*poissonReadout δ χ x a)) := by
  have H := poisson_chord_gradient hd hδ ha hB x v
  simpa using wilson_gradient_endpoint e field (fun t _ => H.2 t) (H.1.intervalIntegrable 0 1)


def boundedGauge : Submodule ℝ (NonzeroMode → ℂ) where
  carrier := {F | ∃ B : ℝ, ∀ k, ‖F k‖ ≤ B}
  zero_mem' := ⟨0, fun _ => by simp⟩
  add_mem' := by
    rintro F G ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun k => (norm_add_le _ _).trans (add_le_add (ha k) (hb k))⟩
  smul_mem' := by
    rintro c F ⟨b,hb⟩
    exact ⟨‖c‖*b,fun k => (norm_smul c (F k)).le.trans (mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _))⟩

def fromGaugePotential (δ : Fin 3 → ℝ) (μ : Measure Spatial) (χ : Spatial → ℝ) : boundedGauge :=
  ⟨fun k => gaugeCoefficient μ χ (orderedTorusMomentum δ k.val),
    ⟨∫ x, |χ x| ∂μ,fun _ => gaugeCoefficient_bound _ _ _⟩⟩

theorem readout_summable {δ : Fin 3 → ℝ} {d a : ℝ} (hd : 0<d) (hδ : ∀ i, d ≤ δ i) (ha : 0<a)
    (χ : boundedGauge) (x : Spatial) :
    Summable (fun k => measuredCharacter a (orderedTorusMomentum δ k.val) x (χ.val k)) := by
  obtain ⟨B,hB⟩ := χ.property
  apply ((damped_torus_moments hd hδ ha 0).mul_right B).of_norm_bounded
  intro k
  change |Real.exp _ * _| ≤ _
  rw [abs_mul,Real.abs_exp]
  simp only [poissonModeRadius,pow_zero,one_mul,←neg_mul]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by simpa using hB k)) (Real.exp_pos _).le

def poissonEvaluation {δ : Fin 3 → ℝ} {d a : ℝ} (hd : 0<d) (hδ : ∀ i, d ≤ δ i) (ha : 0<a)
    (x : Spatial) : boundedGauge →ₗ[ℝ] ℝ where
  toFun χ := poissonReadout δ χ.val x a
  map_add' f g := by
    unfold poissonReadout
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
    exact (readout_summable hd hδ ha f x).tsum_add (readout_summable hd hδ ha g x)
  map_smul' c f := by
    simp only [poissonReadout,Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply]
    exact tsum_mul_left

theorem measurable_readout {Z : Type*} [MeasurableSpace Z] {δ : Fin 3 → ℝ} {d : ℝ}
    (hd : 0<d) (hδ : ∀ i, d ≤ δ i) (χ : boundedGauge) {x : Z → Spatial} {a : Z → ℝ}
    (hx : Measurable x) (ha : Measurable a) (hpos : ∀ z, 0<a z) :
    Measurable (fun z => poissonReadout δ χ.val (x z) (a z)) := by
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset NonzeroMode))
    (fun I => Finset.measurable_sum I fun k _ => (show Measurable (fun z => measuredCharacter (a z)
      (orderedTorusMomentum δ k.val) (x z) (χ.val k)) by dsimp [measuredCharacter,phase]; fun_prop))
  exact tendsto_pi_nhds.mpr fun z => (readout_summable hd hδ (hpos z) χ (x z)).hasSum

end UV.MovingGauss
