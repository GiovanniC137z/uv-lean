import UV.CompletionWilsonSoftRadiusMoments
import UV.WilsonChargeProbeAverage

/-! Electric differentiation of the actual physical-radius average.

The full-probability spatial-moment event defines the same nonlinear
Fredholm weight. Its finite matrix sources are explicitly measurable.
The constructed polynomial majorants justify every fixed electric
derivative and carrier limit under any square-integrable observable
of that common sample. The final specialization uses the actual
radius-R Gaussian field and the single prepared return/history law.
-/

noncomputable section
open MeasureTheory Matrix Finset Filter Set
open scoped Topology ENNReal
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge
open private UV.WilsonSoft.boxKernel_measurable from UV.WilsonSoftClosure
open private UV.WilsonCharge.hop_parameter UV.WilsonCharge.spin_parameter from UV.WilsonChargeMeasured

namespace UV.WilsonSoft

private abbrev Mtorus := normalizedTorusVolume

theorem soft_radius_sample_section_measurable {Ω ι : Type*} [MeasurableSpace Ω]
    (mode : ι → TorusMode) (R M w : ℝ) {h : Ω → Fin 4 → ℝ}
    (mh : ∀ j, Measurable (fun y => h y j))
    {F : Ω → Fin 4 → Bool → Torus → ℂ}
    (mF : ∀ j b, Measurable (fun p : Ω × Torus => F p.1 j b p.2))
    (i k : Fin 4 × ι) :
    Measurable (fun y => softRadiusSampleSection mode R M w (h y) (F y) i k) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j _
  exact ((UV.WilsonCharge.hop_parameter (F := fun y => F y j true) _ _ j ((mh j).div_const R)
    (mF j true)).mul (UV.WilsonCharge.spin_parameter j _ _ 1 w (mh j))).add
      ((UV.WilsonCharge.hop_parameter (F := fun y => F y j false) _ _ j ((mh j).neg.div_const R)
        (mF j false)).mul (UV.WilsonCharge.spin_parameter j _ _ (-1) w (mh j)))

theorem soft_radius_sample_weight_measurable {Ω : Type*} [MeasurableSpace Ω]
    (s : Finset TorusMode) (R M w : ℝ) {h : Ω → Fin 4 → ℝ}
    (mh : ∀ j, Measurable (fun y => h y j))
    {F : Ω → Fin 4 → Bool → Torus → ℂ}
    (mF : ∀ j b, Measurable (fun p : Ω × Torus => F p.1 j b p.2)) :
    Measurable (fun y => softRadiusSampleWeight s R M w (h y) (F y)) := by
  let A := fun y => softRadiusSampleSection (fun k : s => k.val) R M w (h y) (F y)
  have entries (i k : Fin 4 × s) : Measurable (fun y => A y i k) :=
    soft_radius_sample_section_measurable _ R M w mh mF i k
  have determinant : Measurable (fun y => (1 + A y).det) := by
    simp only [Matrix.det_apply]
    apply Finset.measurable_sum
    intro σ _
    apply Measurable.const_smul
    exact Finset.measurable_prod _ fun i _ => measurable_const.add (entries _ _)
  have trace : Measurable (fun y => (A y).trace) := Finset.measurable_sum _ fun i _ => entries i i
  have first : Measurable (fun y => softRadiusFirstWeight R M w (h y) (F y)) := by
    apply Finset.measurable_sum
    intro j _
    apply Measurable.mul (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul ((UV.WilsonSoft.boxKernel_measurable R).comp (mh j))).div_const M))
    exact ((mF j true).stronglyMeasurable.integral_prod_right' (ν := Mtorus)).measurable.add
      ((mF j false).stronglyMeasurable.integral_prod_right' (ν := Mtorus)).measurable
  exact (Complex.continuous_exp.measurable.comp first).mul
    (determinant.mul (Complex.continuous_exp.measurable.comp trace.neg))

def SoftRadiusSampleGood (X : Fin 4 → Bool → Torus → ℝ) : Prop :=
  ∀ j b (n : ℕ), MemLp (fun x => |X j b x| ^ n) 2 Mtorus

def softRadiusRandomWeight {Ω : Type*} [MeasurableSpace Ω] {R : ℝ}
    (hR : 1 ≤ R) (M w : ℝ) (h : Ω → Fin 4 → ℝ)
    {X : Ω → Fin 4 → Bool → Torus → ℝ}
    (mX : ∀ j b, Measurable (fun q : Ω × Torus => X q.1 j b q.2))
    (e : ℝ) (y : Ω) : ℂ := by
  classical
  exact if good : SoftRadiusSampleGood (X y) then
    softRadiusMeasuredWeight hR M w (h y)
      (fun j b => (mX j b).comp (measurable_const.prodMk measurable_id)) good e
  else 0

theorem soft_radius_spatial_good_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin 4 → Bool → Torus → ℝ}
    (mX : ∀ j b, Measurable (fun q : Ω × Torus => X q.1 j b q.2))
    (joint : ∀ j b (n : ℕ),
      MemLp (fun q : Ω × Torus => |X q.1 j b q.2| ^ n) 2 (μ.prod Mtorus)) :
    ∀ᵐ y ∂μ, SoftRadiusSampleGood (X y) := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro b
  apply ae_all_iff.mpr
  intro n
  filter_upwards [(joint j b n).integrable_sq.prod_right_ae] with y hy
  have my : Measurable (fun x => |X y j b x| ^ n) :=
    (((mX j b).comp (measurable_const.prodMk measurable_id)).abs).pow_const n
  exact (memLp_two_iff_integrable_sq my.aestronglyMeasurable).mpr hy

theorem soft_radius_random_weight_on_good {Ω : Type*} [MeasurableSpace Ω] {R : ℝ}
    (hR : 1 ≤ R) (M w : ℝ) (h : Ω → Fin 4 → ℝ)
    {X : Ω → Fin 4 → Bool → Torus → ℝ}
    (mX : ∀ j b, Measurable (fun q : Ω × Torus => X q.1 j b q.2))
    (y : Ω) (good : SoftRadiusSampleGood (X y)) :
    (fun e => softRadiusRandomWeight hR M w h mX e y) =
      softRadiusMeasuredWeight hR M w (h y)
        (fun j b => (mX j b).comp (measurable_const.prodMk measurable_id)) good := by
  funext e
  simp only [softRadiusRandomWeight, dif_pos good]

/-- All fixed electric orders of the actual nonlinear source may be
integrated and the full-spin carrier cutoff removed under the same
square-integrable sample observable. -/
theorem soft_radius_averaged_sample_orders {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℝ} (hR : 1 ≤ R)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w) (h : Ω → Fin 4 → ℝ)
    (mh : ∀ j, Measurable (fun y => h y j))
    (hh : ∀ y j, h y j ∈ Icc (1 : ℝ) 2)
    {X : Ω → Fin 4 → Bool → Torus → ℝ}
    (mX : ∀ j b, Measurable (fun q : Ω × Torus => X q.1 j b q.2))
    (joint : ∀ j b (n : ℕ),
      MemLp (fun q : Ω × Torus => |X q.1 j b q.2| ^ n) 2 (μ.prod Mtorus))
    (f : Ω → ℂ) (hf : MemLp f 2 μ) :
    let N := softRadiusRandomWeight hR M w h mX
    let cut := fun s e y => softRadiusSampleWeight s R M w (h y)
      (fun j b x => phaseMark 0 e (X y j b x))
    ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ y, f y * N e y ∂μ) ∧
      (∀ s, ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ y, f y * cut s e y ∂μ)) ∧
      ∀ (n : ℕ) (e : ℝ),
        Integrable (fun y => f y * iteratedDeriv n (fun v => N v y) e) μ ∧
        iteratedDeriv n (fun v => ∫ y, f y * N v y ∂μ) e =
          ∫ y, f y * iteratedDeriv n (fun v => N v y) e ∂μ ∧
        Tendsto (fun s => iteratedDeriv n (fun v => ∫ y, f y * cut s v y ∂μ) e)
          atTop (𝓝 (iteratedDeriv n (fun v => ∫ y, f y * N v y ∂μ) e)) := by
  intro N cut
  have good := soft_radius_spatial_good_ae mX joint
  obtain ⟨C, hC, bound⟩ := soft_radius_sample_response_bounds hR M hw
  let B := fun n y => responseMajorant C (X y) n
  have mem (n) : MemLp (B n) 2 μ := majorant_mem_two joint hC n
  have meas (s) (e : ℝ) : AEStronglyMeasurable (cut s e) μ := by
    apply Measurable.aestronglyMeasurable
    apply soft_radius_sample_weight_measurable s R M w mh
    intro j b
    simp only [phaseMark, pow_zero, one_mul]
    change Measurable (fun q : Ω × Torus =>
      Complex.exp ((e : ℂ) * (-Complex.I * (X q.1 j b q.2 : ℂ))))
    exact Complex.continuous_exp.measurable.comp
      (((Complex.continuous_ofReal.measurable.comp (mX j b)).const_mul (-Complex.I)).const_mul (e : ℂ))
  have paths : ∀ᵐ y ∂μ, ContDiff ℝ (⊤ : ℕ∞) (fun v => N v y) ∧
      (∀ s, ContDiff ℝ (⊤ : ℕ∞) (fun v => cut s v y)) ∧ ∀ n e,
      (∀ s, ‖iteratedDeriv n (fun v => cut s v y) e‖ ≤ B n y) ∧
      ‖iteratedDeriv n (fun v => N v y) e‖ ≤ B n y ∧
      Tendsto (fun s => iteratedDeriv n (fun v => cut s v y) e) atTop
        (𝓝 (iteratedDeriv n (fun v => N v y) e)) := by
    filter_upwards [good] with y my
    let mx : ∀ j b, Measurable (X y j b) := fun j b => (mX j b).comp (measurable_const.prodMk measurable_id)
    have eqN : (fun v => N v y) = softRadiusMeasuredWeight hR M w (h y) mx my :=
      soft_radius_random_weight_on_good hR M w h mX y my
    have source := soft_radius_source_smooth hR M w (h y) mx my
    have full := soft_radius_sample_charge_orders hR M w (h y) mx my
    simp only [eqN]
    refine ⟨full.1, fun s => ?_, fun n e => ?_⟩
    · change ContDiff ℝ (⊤ : ℕ∞)
        (fun v => softRadiusSampleWeight s R M w (h y) (fun j b x => phaseMark 0 v (X y j b x)))
      rw [soft_radius_sample_curve_cut hR M w (h y) mx my s]
      exact ((cut_regular _).restrict_scalars ℝ).comp source.1
    · have b := bound (h y) (hh y) mx my n e
      exact ⟨b.1, b.2, full.2 n e⟩
  exact averaged_probe_orders atTop N cut meas B mem paths f hf

def softRadiusPreparedWeight {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2)) :
    ℝ → PreparedSample → ℂ :=
  softRadiusRandomWeight hR M w (fun y j => (y.1.2 j : ℝ))
    (soft_radius_prepared_interval_measurable R hZ)

/-- This endpoint discharges the random-field moment hypotheses
using the constructed radius-R Gaussian law and its one shared return. -/
theorem soft_radius_prepared_average_orders {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot → PhotonSample → ℝ}
    (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (f : PreparedSample → ℂ)
    (hf : MemLp f 2 (((normalizedReturn d).prod η).prod ν)) :
    let μ := ((normalizedReturn d).prod η).prod ν
    let N := softRadiusPreparedWeight hR M w hZ
    let cut := fun s e y => softRadiusSampleWeight s R M w (fun j => (y.1.2 j : ℝ))
      (fun j b x => phaseMark 0 e (softRadiusPreparedInterval R Z y j b x))
    ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ y, f y * N e y ∂μ) ∧
      (∀ s, ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ y, f y * cut s e y ∂μ)) ∧
      ∀ (n : ℕ) (e : ℝ),
        Integrable (fun y => f y * iteratedDeriv n (fun v => N v y) e) μ ∧
        iteratedDeriv n (fun v => ∫ y, f y * N v y ∂μ) e =
          ∫ y, f y * iteratedDeriv n (fun v => N v y) e ∂μ ∧
        Tendsto (fun s => iteratedDeriv n (fun v => ∫ y, f y * cut s v y ∂μ) e)
          atTop (𝓝 (iteratedDeriv n (fun v => ∫ y, f y * N v y ∂μ) e)) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro μ N cut
  exact soft_radius_averaged_sample_orders (μ := μ) hR M hw
    (fun y j => (y.1.2 j : ℝ))
    (fun j => measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd))
    (fun y j => (y.1.2 j).2) (soft_radius_prepared_interval_measurable R hZ)
    (soft_radius_prepared_spatial_moments hR hd η field hZ).1 f hf

end UV.WilsonSoft
