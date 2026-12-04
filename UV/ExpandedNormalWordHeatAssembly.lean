import UV.ExpandedNormalWordCompletion
import UV.ExpandedRadialHeatKernel
import UV.ExpandedRadialFriedrichs
import UV.ContinueCollarGreenOperator

/-! Actual heat/Green assembly for finite scalar words. The endpoint
identities are transferred only through distinct cyclic coordinates.
The preserved charged-row estimates instantiate the actual spectral
Green tail; no product-a.e. identity is restricted to a diagonal.
This source is an uncompiled draft until its ordinary strict gate passes. -/

/-! Exact relocated neutral depth block; incorporate into the normal-word assembly. -/
noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.ExpandedNormalWord UV.RoughCurvature
open scoped InnerProductSpace Topology ENNReal
namespace UV.ExpandedPositiveHeatGreen

def neutralDepthInitial {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {T : ℝ} (hT : 0 < T)
    (z w : ℝ) : ℝ :=
  (neutralRadialHeatData b e he).initialKernel hT (collarRadius z) (collarRadius w) /
    (collarRadius z ^ 2 * collarRadius w ^ 2)

theorem neutralDepthInitial_formula {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {T : ℝ} (hT : 0 < T)
    {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    neutralDepthInitial b e he hT z w = min z w -
      neutralHeatTailKernel b e he T (collarRadius z) (collarRadius w) /
        (collarRadius z ^ 2 * collarRadius w ^ 2) := by
  have hr := collarRadius_in_unit_interval hz
  have hs := collarRadius_in_unit_interval hw
  have hg := neutral_collar_green_exact hr.1 hs.1
  rw [collarDepth_radius hz.le, collarDepth_radius hw.le] at hg
  simp only [collarModeGreen] at hg
  unfold neutralDepthInitial RadialHeatData.initialKernel
  rw [neutralRadialHeatData_tail b e he hT]
  change (neutralKernel (collarRadius z) (collarRadius w) - _) / _ = _
  rw [neutralKernel, if_pos ⟨⟨hr.1, hr.2.le⟩, ⟨hs.1, hs.2.le⟩⟩, hg, sub_div]
  congr 1
  exact mul_div_cancel_left₀ (min z w)
    (mul_ne_zero (pow_ne_zero 2 hr.1.ne') (pow_ne_zero 2 hs.1.ne'))

theorem neutralDepthInitial_deep_lower {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ z w : ℝ, (K : ℝ) ≤ z → (K : ℝ) ≤ w →
      (1 / 2 : ℝ) * min z w ≤ neutralDepthInitial b e he hT z w := by
  obtain ⟨B, _, htail⟩ := neutralHeatTailKernel_quadratic_bound b e he
  let C := (6 / T ^ 3) * B ^ 2
  obtain ⟨K, hK⟩ := exists_nat_ge (max 1 (2 * C))
  have hK1 : (1 : ℝ) ≤ K := (le_max_left _ _).trans hK
  have hKnat : 1 ≤ K := by exact_mod_cast hK1
  refine ⟨K, hKnat, ?_⟩
  intro z w hz hw
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one (hK1.trans hz)
  have hw0 : 0 < w := lt_of_lt_of_le zero_lt_one (hK1.trans hw)
  have hr := collarRadius_in_unit_interval hz0
  have hs := collarRadius_in_unit_interval hw0
  have hd : 0 < collarRadius z ^ 2 * collarRadius w ^ 2 :=
    mul_pos (pow_pos hr.1 2) (pow_pos hs.1 2)
  have hb := htail T (collarRadius z) (collarRadius w) hT hr hs
  have hquot : neutralHeatTailKernel b e he T (collarRadius z) (collarRadius w) /
      (collarRadius z ^ 2 * collarRadius w ^ 2) ≤ C := by
    apply (div_le_iff₀ hd).mpr
    exact (le_abs_self _).trans (hb.trans_eq (by dsimp only [C]; ring))
  have hmin : 2 * C ≤ min z w :=
    le_min ((le_max_right _ _).trans (hK.trans hz))
      ((le_max_right _ _).trans (hK.trans hw))
  rw [neutralDepthInitial_formula b e he hT hz0 hw0]
  linarith

end UV.ExpandedPositiveHeatGreen
end

noncomputable section

namespace UV.ExpandedNormalWord

section ChargedRowsInL2

open Real Set MeasureTheory UV.RoughCurvature UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped InnerProductSpace

private instance chargedRows_radialFinite : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

def chargedModeParameter (j : ℤ) : ℝ := |(j : ℝ)| / 3

theorem chargedModeParameter_pos (j : ℤ) (hj : j ≠ 0) :
    0 < chargedModeParameter j := by
  have ha : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  exact div_pos ha (by norm_num)

/-- A uniform bound for the literal charged kernel gives the same
bound for the norm of its actual Green row, with no extra constant. -/
theorem chargedModeGreenRow_norm_le (j : ℤ) (hj : j ≠ 0)
    {r C : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hC : 0 ≤ C)
    (hbound : ∀ s ∈ Ioo (0 : ℝ) 1, |modeRadialGreen j r s| ≤ C) :
    ‖greenRow (chargedModeParameter_pos j hj) r‖ ≤ C := by
  have hmem : ∀ᵐ s ∂radialMeasure, s ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  have hae : ∀ᵐ s ∂radialMeasure,
      ‖greenRow (chargedModeParameter_pos j hj) r s‖ ≤ C := by
    filter_upwards [hmem, greenRow_coe (chargedModeParameter_pos j hj) r] with s hs hrow
    rw [hrow, Real.norm_eq_abs, collarGreenKernel,
      if_pos ⟨⟨hr.1, hr.2.le⟩, ⟨hs.1, hs.2.le⟩⟩]
    simpa only [modeRadialGreen, if_neg hj, chargedModeParameter] using hbound s hs
  simpa [measureUnivNNReal, radialMeasure] using Lp.norm_le_of_ae_bound hC hae

theorem chargedModeGreenRow_uniform_small_deep (j : ℤ) (hj : j ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ∈ Ioo (0 : ℝ) 1, 2 * R ≤ collarDepth r →
      ‖greenRow (chargedModeParameter_pos j hj) r‖ ≤ ε * r ^ 2 := by
  obtain ⟨R, hR, hbound⟩ := modeRadialGreen_uniform_small_deep j hj hε
  refine ⟨R, hR, ?_⟩
  intro r hr hdepth
  exact chargedModeGreenRow_norm_le j hj hr (mul_nonneg hε.le (sq_nonneg r))
    (hbound r hr hdepth)

theorem chargedModeGreenRow_uniform_small_near_tip (j : ℤ) (hj : j ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) ρ,
      ‖greenRow (chargedModeParameter_pos j hj) r‖ ≤ ε * r ^ 2 := by
  obtain ⟨ρ, hρ, hbound⟩ := modeRadialGreen_uniform_small_near_tip j hj hε
  refine ⟨ρ, hρ, ?_⟩
  intro r hr
  exact chargedModeGreenRow_norm_le j hj ⟨hr.1, hr.2.trans hρ.2⟩
    (mul_nonneg hε.le (sq_nonneg r)) (hbound r hr)

/-- An actual Green-row sandwich with any fixed bounded middle factor
is uniformly negligible after division by the leading two endpoint
factors. The first spectral heat multiplier is one such bounded factor;
its identification with a finite-duration tail is a separate theorem. -/
theorem chargedModeGreenRow_sandwich_small_deep (j : ℤ) (hj : j ≠ 0)
    (T : RealRadialL2 →L[ℝ] RealRadialL2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ∈ Ioo (0 : ℝ) 1, 2 * R ≤ collarDepth r →
      ∀ s ∈ Ioo (0 : ℝ) 1, 2 * R ≤ collarDepth s →
        |⟪greenRow (chargedModeParameter_pos j hj) r,
          T (greenRow (chargedModeParameter_pos j hj) s)⟫_ℝ| ≤ ε * r ^ 2 * s ^ 2 := by
  let δ := sqrt (ε / (‖T‖ + 1))
  have hden : 0 < ‖T‖ + 1 := by linarith [norm_nonneg T]
  have hδ : 0 < δ := sqrt_pos.mpr (div_pos hε hden)
  have hcoef : ‖T‖ * δ ^ 2 ≤ ε := by
    have hsquare : δ ^ 2 = ε / (‖T‖ + 1) := sq_sqrt (div_nonneg hε.le hden.le)
    rw [hsquare]
    have hcancel : (ε / (‖T‖ + 1)) * (‖T‖ + 1) = ε :=
      div_mul_cancel₀ ε hden.ne'
    nlinarith [div_nonneg hε.le hden.le]
  obtain ⟨R, hR, hbound⟩ := chargedModeGreenRow_uniform_small_deep j hj hδ
  refine ⟨R, hR, ?_⟩
  intro r hr hdepthr s hs hdepths
  calc
    _ ≤ ‖greenRow (chargedModeParameter_pos j hj) r‖ *
        ‖T (greenRow (chargedModeParameter_pos j hj) s)‖ := abs_real_inner_le_norm _ _
    _ ≤ (δ * r ^ 2) * (‖T‖ * (δ * s ^ 2)) :=
      mul_le_mul (hbound r hr hdepthr)
        ((T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hbound s hs hdepths) (norm_nonneg T)))
        (norm_nonneg _) (mul_nonneg hδ.le (sq_nonneg r))
    _ = (‖T‖ * δ ^ 2) * (r ^ 2 * s ^ 2) := by ring
    _ ≤ ε * (r ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg r) (sq_nonneg s))
    _ = _ := by ring

def chargedDepthRemainder (j : ℤ) (hj : j ≠ 0)
    (T : RealRadialL2 →L[ℝ] RealRadialL2) (z w : ℝ) : ℝ :=
  collarModeGreen j z w -
    ⟪greenRow (chargedModeParameter_pos j hj) (collarRadius z),
      T (greenRow (chargedModeParameter_pos j hj) (collarRadius w))⟫_ℝ /
        (collarRadius z ^ 2 * collarRadius w ^ 2)

theorem chargedDepthRemainder_radial_identity (j : ℤ) (hj : j ≠ 0)
    (T : RealRadialL2 →L[ℝ] RealRadialL2) {r s : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    r ^ 2 * s ^ 2 * chargedDepthRemainder j hj T (collarDepth r) (collarDepth s) =
      modeRadialGreen j r s -
        ⟪greenRow (chargedModeParameter_pos j hj) r,
          T (greenRow (chargedModeParameter_pos j hj) s)⟫_ℝ := by
  rw [chargedDepthRemainder, collarRadius_depth hr.1, collarRadius_depth hs.1,
    modeRadialGreen_exact j hr.1 hs.1]
  field_simp [hr.1.ne', hs.1.ne']

/-- Removing any fixed bounded Green-row sandwich preserves a positive
charged depth-kernel lower bound when both endpoints are deep and their
depth difference is at most one. The threshold is a natural number,
ready for the full-dimensional unit-box divergence argument. -/
theorem chargedDepthRemainder_deep_lower (j : ℤ) (hj : j ≠ 0)
    (T : RealRadialL2 →L[ℝ] RealRadialL2) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ z w : ℝ, (K : ℝ) ≤ z → (K : ℝ) ≤ w →
      |z - w| ≤ 1 → chargedGreenDeepConstant j 1 / 2 ≤ chargedDepthRemainder j hj T z w := by
  have hc : 0 < chargedGreenDeepConstant j 1 := chargedGreenDeepConstant_pos j hj 1
  obtain ⟨R, hR, hsmall⟩ := chargedModeGreenRow_sandwich_small_deep j hj T
    (div_pos hc (by norm_num : (0 : ℝ) < 2))
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * R)
  have hKreal : (1 : ℝ) ≤ (K : ℝ) := (by linarith : (1 : ℝ) ≤ 2 * R).trans hK
  have hKnat : 1 ≤ K := by exact_mod_cast hKreal
  refine ⟨K, hKnat, ?_⟩
  intro z w hz hw hdiff
  have hz1 : 1 ≤ z := hKreal.trans hz
  have hw1 : 1 ≤ w := hKreal.trans hw
  have hr := collarRadius_in_unit_interval (by linarith : (0 : ℝ) < z)
  have hs := collarRadius_in_unit_interval (by linarith : (0 : ℝ) < w)
  have hdepthr : 2 * R ≤ collarDepth (collarRadius z) := by
    rw [collarDepth_radius (by linarith : (0 : ℝ) ≤ z)]
    exact hK.trans hz
  have hdepths : 2 * R ≤ collarDepth (collarRadius w) := by
    rw [collarDepth_radius (by linarith : (0 : ℝ) ≤ w)]
    exact hK.trans hw
  have htail := hsmall (collarRadius z) hr hdepthr (collarRadius w) hs hdepths
  have hden : 0 < collarRadius z ^ 2 * collarRadius w ^ 2 :=
    mul_pos (pow_pos hr.1 2) (pow_pos hs.1 2)
  have hquot :
      ⟪greenRow (chargedModeParameter_pos j hj) (collarRadius z),
        T (greenRow (chargedModeParameter_pos j hj) (collarRadius w))⟫_ℝ /
          (collarRadius z ^ 2 * collarRadius w ^ 2) ≤ chargedGreenDeepConstant j 1 / 2 := by
    apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ |⟪greenRow (chargedModeParameter_pos j hj) (collarRadius z),
          T (greenRow (chargedModeParameter_pos j hj) (collarRadius w))⟫_ℝ| := le_abs_self _
      _ ≤ _ := htail
      _ = _ := by ring
  have hgreen := collarModeGreen_charged_deep_lower j hj hz1 hw1 hdiff
  unfold chargedDepthRemainder
  linarith


end ChargedRowsInL2

section AlmostEverywhereCycles

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal BigOperators

/-- A pair of distinct coordinates in a finite product preserves null
sets of the two-coordinate product measure. No finite total mass or
probability normalization is required. -/
theorem quasiMeasurePreserving_fin_pair {n : ℕ} {X : Type*}
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    QuasiMeasurePreserving (fun x : Fin (n + 1) → X => (x i, x j))
      (Measure.pi (fun _ : Fin (n + 1) => μ)) (μ.prod μ) := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  have hsplit := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => μ) i).quasiMeasurePreserving
  have heval := MeasureTheory.QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id μ)
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) k)
  have hpair : QuasiMeasurePreserving
      (fun x : Fin (n + 1) → X => (x i, x (i.succAbove k)))
      (Measure.pi (fun _ : Fin (n + 1) => μ)) (μ.prod μ) := heval.comp hsplit
  simpa only [hk] using hpair

theorem cyclic_successor_ne {n : ℕ} (i : Fin (n + 2)) : i ≠ i + 1 := by
  intro h
  have h01 : (0 : Fin (n + 2)) = 1 :=
    add_left_cancel (show i + 0 = i + 1 by simpa only [add_zero] using h)
  have hv := congrArg Fin.val h01
  norm_num at hv

/-- Independent duration integration can be performed simultaneously
on every edge of a nondegenerate cycle when the endpoint identities
hold only product almost everywhere. Distinctness is proved for every
cyclic successor; no diagonal specialization is used. -/
theorem ae_cyclic_duration_product {n : ℕ} {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (K : Fin (n + 2) → X → X → Y → ℝ≥0∞)
    (G : Fin (n + 2) → X → X → ℝ≥0∞)
    (hK : ∀ i r s, Measurable (K i r s))
    (hG : ∀ i, ∀ᵐ p ∂μ.prod μ,
      (∫⁻ t, K i p.1 p.2 t ∂ν) = G i p.1 p.2) :
    ∀ᵐ r ∂Measure.pi (fun _ : Fin (n + 2) => μ),
      (∫⁻ u : Fin (n + 2) → Y, ∏ i, K i (r i) (r (i + 1)) (u i)
        ∂Measure.pi (fun _ : Fin (n + 2) => ν)) =
          ∏ i, G i (r i) (r (i + 1)) := by
  have hEdges : ∀ᵐ r ∂Measure.pi (fun _ : Fin (n + 2) => μ),
      ∀ i, (∫⁻ t, K i (r i) (r (i + 1)) t ∂ν) = G i (r i) (r (i + 1)) := by
    apply ae_all_iff.mpr
    intro i
    exact (quasiMeasurePreserving_fin_pair μ i (i + 1) (cyclic_successor_ne i)).ae (hG i)
  filter_upwards [hEdges] with r hr
  rw [UV.network_lintegral_fintype_prod (fun _ : Fin (n + 2) => ν)
    (fun i t => K i (r i) (r (i + 1)) t) (fun i => hK i _ _)]
  exact Finset.prod_congr rfl fun i _ => hr i

theorem cyclic_duration_lintegral_eq {n : ℕ} {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (K : Fin (n + 2) → X → X → Y → ℝ≥0∞)
    (G : Fin (n + 2) → X → X → ℝ≥0∞)
    (hK : ∀ i r s, Measurable (K i r s))
    (hG : ∀ i, ∀ᵐ p ∂μ.prod μ,
      (∫⁻ t, K i p.1 p.2 t ∂ν) = G i p.1 p.2)
    (W : (Fin (n + 2) → X) → ℝ≥0∞) :
    (∫⁻ r, W r *
      (∫⁻ u : Fin (n + 2) → Y, ∏ i, K i (r i) (r (i + 1)) (u i)
        ∂Measure.pi (fun _ : Fin (n + 2) => ν))
      ∂Measure.pi (fun _ : Fin (n + 2) => μ)) =
        ∫⁻ r, W r * ∏ i, G i (r i) (r (i + 1))
          ∂Measure.pi (fun _ : Fin (n + 2) => μ) := by
  apply lintegral_congr_ae
  filter_upwards [ae_cyclic_duration_product μ ν K G hK hG] with r hr
  rw [hr]

/-- Countably many angular routings share one full-measure set of
vertex tuples. The routing sum therefore commutes with this exact
edge replacement even when its extended value is infinite. -/
theorem cyclic_routing_duration_lintegral_eq {n : ℕ} {A X Y : Type*}
    [Countable A] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (K : A → Fin (n + 2) → X → X → Y → ℝ≥0∞)
    (G : A → Fin (n + 2) → X → X → ℝ≥0∞)
    (hK : ∀ a i r s, Measurable (K a i r s))
    (hG : ∀ a i, ∀ᵐ p ∂μ.prod μ,
      (∫⁻ t, K a i p.1 p.2 t ∂ν) = G a i p.1 p.2)
    (W : A → (Fin (n + 2) → X) → ℝ≥0∞) :
    (∫⁻ r, ∑' a, W a r *
      (∫⁻ u : Fin (n + 2) → Y, ∏ i, K a i (r i) (r (i + 1)) (u i)
        ∂Measure.pi (fun _ : Fin (n + 2) => ν))
      ∂Measure.pi (fun _ : Fin (n + 2) => μ)) =
        ∫⁻ r, ∑' a, W a r * ∏ i, G a i (r i) (r (i + 1))
          ∂Measure.pi (fun _ : Fin (n + 2) => μ) := by
  have hall : ∀ᵐ r ∂Measure.pi (fun _ : Fin (n + 2) => μ),
      ∀ a, (∫⁻ u : Fin (n + 2) → Y, ∏ i, K a i (r i) (r (i + 1)) (u i)
        ∂Measure.pi (fun _ : Fin (n + 2) => ν)) =
          ∏ i, G a i (r i) (r (i + 1)) := by
    apply ae_all_iff.mpr
    intro a
    exact ae_cyclic_duration_product μ ν (K a) (G a) (hK a) (hG a)
  apply lintegral_congr_ae
  filter_upwards [hall] with r hr
  exact tsum_congr fun a => congrArg (fun v => W a r * v) (hr a)

end AlmostEverywhereCycles

section ActualHeatCycles

open MeasureTheory Set UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped ENNReal BigOperators

private instance heatCycles_radialFinite : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

set_option maxHeartbeats 800000 in
/-- The exact full-duration identity for genuine radial heat data on
each interval. The input is the actual spectral construction; the
product-a.e. Green identity is a proved theorem, not a hypothesis. -/
theorem radialHeatData_cycle_full {n : ℕ} (ι : Fin (n + 2) → Type*)
    (d : ∀ i, RadialHeatData (ι i))
    (W : (Fin (n + 2) → ℝ) → ℝ≥0∞) :
    (∫⁻ r, W r *
      (∫⁻ u : Fin (n + 2) → ℝ, ∏ i,
        ENNReal.ofReal ((d i).heatKernel (u i) (r i) (r (i + 1)))
        ∂Measure.pi (fun _ : Fin (n + 2) => volume.restrict (Ioi (0 : ℝ))))
      ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure)) =
        ∫⁻ r, W r * ∏ i, ENNReal.ofReal ((d i).kernel (r i) (r (i + 1)))
          ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure) := by
  refine cyclic_duration_lintegral_eq (n := n) (X := ℝ) (Y := ℝ)
    radialMeasure (volume.restrict (Ioi (0 : ℝ)))
    (fun i r s t => ENNReal.ofReal ((d i).heatKernel t r s))
    (fun i r s => ENNReal.ofReal ((d i).kernel r s)) ?_ ?_ W
  · intro i r s
    have hpair : Measurable (fun t : ℝ => (t, (r, s))) :=
      measurable_id.prodMk measurable_const
    exact ((d i).heatKernel_measurable.comp
      hpair).ennreal_ofReal
  · intro i
    exact (d i).heatKernel_lintegral_green

set_option maxHeartbeats 800000 in
/-- Ordinary independent durations in the source's open cube. The
single upper endpoint has zero Lebesgue measure, so the proved Ioc
identity applies without changing the duration law. -/
theorem radialHeatData_cycle_initial {n : ℕ} (ι : Fin (n + 2) → Type*)
    (d : ∀ i, RadialHeatData (ι i)) {T : ℝ} (hT : 0 < T)
    (W : (Fin (n + 2) → ℝ) → ℝ≥0∞) :
    (∫⁻ r, W r *
      (∫⁻ u : Fin (n + 2) → ℝ, ∏ i,
        ENNReal.ofReal ((d i).heatKernel (u i) (r i) (r (i + 1)))
        ∂Measure.pi (fun _ : Fin (n + 2) => volume.restrict (Ioo (0 : ℝ) T)))
      ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure)) =
        ∫⁻ r, W r * ∏ i, ENNReal.ofReal ((d i).initialKernel hT (r i) (r (i + 1)))
          ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure) := by
  refine cyclic_duration_lintegral_eq (n := n) (X := ℝ) (Y := ℝ)
    radialMeasure (volume.restrict (Ioo (0 : ℝ) T))
    (fun i r s t => ENNReal.ofReal ((d i).heatKernel t r s))
    (fun i r s => ENNReal.ofReal ((d i).initialKernel hT r s)) ?_ ?_ W
  · intro i r s
    have hpair : Measurable (fun t : ℝ => (t, (r, s))) :=
      measurable_id.prodMk measurable_const
    exact ((d i).heatKernel_measurable.comp
      hpair).ennreal_ofReal
  · intro i
    simpa only [restrict_Ioo_eq_restrict_Ioc] using (d i).heatKernel_lintegral_initial hT

set_option maxHeartbeats 800000 in
/-- The full positive sum over actual countable angular routings. -/
theorem radialHeatData_routing_full {n : ℕ} {A : Type*} [Countable A]
    (ι : A → Fin (n + 2) → Type*) (d : ∀ a i, RadialHeatData (ι a i))
    (W : A → (Fin (n + 2) → ℝ) → ℝ≥0∞) :
    (∫⁻ r, ∑' a, W a r *
      (∫⁻ u : Fin (n + 2) → ℝ, ∏ i,
        ENNReal.ofReal ((d a i).heatKernel (u i) (r i) (r (i + 1)))
        ∂Measure.pi (fun _ : Fin (n + 2) => volume.restrict (Ioi (0 : ℝ))))
      ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure)) =
        ∫⁻ r, ∑' a, W a r * ∏ i, ENNReal.ofReal ((d a i).kernel (r i) (r (i + 1)))
          ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure) := by
  refine cyclic_routing_duration_lintegral_eq (n := n) (A := A) (X := ℝ) (Y := ℝ)
    radialMeasure (volume.restrict (Ioi (0 : ℝ)))
    (fun a i r s t => ENNReal.ofReal ((d a i).heatKernel t r s))
    (fun a i r s => ENNReal.ofReal ((d a i).kernel r s)) ?_ ?_ W
  · intro a i r s
    have hpair : Measurable (fun t : ℝ => (t, (r, s))) :=
      measurable_id.prodMk measurable_const
    exact ((d a i).heatKernel_measurable.comp
      hpair).ennreal_ofReal
  · intro a i
    exact (d a i).heatKernel_lintegral_green

set_option maxHeartbeats 800000 in
/-- The corresponding exact positive routing sum on a finite ordinary
cube, including divergent extended values on both sides. -/
theorem radialHeatData_routing_initial {n : ℕ} {A : Type*} [Countable A]
    (ι : A → Fin (n + 2) → Type*) (d : ∀ a i, RadialHeatData (ι a i))
    {T : ℝ} (hT : 0 < T) (W : A → (Fin (n + 2) → ℝ) → ℝ≥0∞) :
    (∫⁻ r, ∑' a, W a r *
      (∫⁻ u : Fin (n + 2) → ℝ, ∏ i,
        ENNReal.ofReal ((d a i).heatKernel (u i) (r i) (r (i + 1)))
        ∂Measure.pi (fun _ : Fin (n + 2) => volume.restrict (Ioo (0 : ℝ) T)))
      ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure)) =
        ∫⁻ r, ∑' a, W a r * ∏ i,
          ENNReal.ofReal ((d a i).initialKernel hT (r i) (r (i + 1)))
          ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure) := by
  refine cyclic_routing_duration_lintegral_eq (n := n) (A := A) (X := ℝ) (Y := ℝ)
    radialMeasure (volume.restrict (Ioo (0 : ℝ) T))
    (fun a i r s t => ENNReal.ofReal ((d a i).heatKernel t r s))
    (fun a i r s => ENNReal.ofReal ((d a i).initialKernel hT r s)) ?_ ?_ W
  · intro a i r s
    have hpair : Measurable (fun t : ℝ => (t, (r, s))) :=
      measurable_id.prodMk measurable_const
    exact ((d a i).heatKernel_measurable.comp
      hpair).ennreal_ofReal
  · intro a i
    simpa only [restrict_Ioo_eq_restrict_Ioc] using (d a i).heatKernel_lintegral_initial hT

end ActualHeatCycles

section ChargedHeatRemainder

open Real Set UV.RoughCurvature UV.CollarEigenmode
open UV.ExpandedPositiveHeatGreen UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedRadialOperator
open scoped InnerProductSpace

def chargedTailMultiplier {ι : Type*} (j : ℤ) (hj : j ≠ 0)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator (chargedModeParameter_pos j hj) (b i) = e i • b i)
    {T : ℝ} (hT : 0 < T) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  powerHeat b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr
      (greenOperator_eigenvalue_pos (chargedModeParameter_pos j hj)
        (b.orthonormal.ne_zero i) (he i))).le) 1 hT

theorem chargedRadialHeatData_tail_rows {ι : Type*} (j : ℤ) (hj : j ≠ 0)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator (chargedModeParameter_pos j hj) (b i) = e i • b i)
    {T : ℝ} (hT : 0 < T) (r s : ℝ) :
    (chargedRadialHeatData (chargedModeParameter_pos j hj) b e he).tailKernel hT r s =
      ⟪greenRow (chargedModeParameter_pos j hj) r,
        chargedTailMultiplier j hj b e he hT (greenRow (chargedModeParameter_pos j hj) s)⟫_ℝ := by
  have hrow (x : ℝ) :
      (chargedRadialHeatData (chargedModeParameter_pos j hj) b e he).row x =
        greenRow (chargedModeParameter_pos j hj) x :=
    kernelRow_charged (chargedModeParameter_pos j hj) x
  change ⟪(chargedRadialHeatData (chargedModeParameter_pos j hj) b e he).row r,
    chargedTailMultiplier j hj b e he hT
      ((chargedRadialHeatData (chargedModeParameter_pos j hj) b e he).row s)⟫_ℝ = _
  rw [hrow r, hrow s]

def chargedDataDepthInitial {ι : Type*} (j : ℤ) (hj : j ≠ 0)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator (chargedModeParameter_pos j hj) (b i) = e i • b i)
    {T : ℝ} (hT : 0 < T) (z w : ℝ) : ℝ :=
  (chargedRadialHeatData (chargedModeParameter_pos j hj) b e he).initialKernel hT
    (collarRadius z) (collarRadius w) / (collarRadius z ^ 2 * collarRadius w ^ 2)

/-- The actual charged finite-duration Green remainder has exactly the
row-sandwich form already controlled at the tip. -/
theorem chargedDataDepthInitial_eq_remainder {ι : Type*} (j : ℤ) (hj : j ≠ 0)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator (chargedModeParameter_pos j hj) (b i) = e i • b i)
    {T : ℝ} (hT : 0 < T) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    chargedDataDepthInitial j hj b e he hT z w =
      chargedDepthRemainder j hj (chargedTailMultiplier j hj b e he hT) z w := by
  have hr := collarRadius_in_unit_interval hz
  have hs := collarRadius_in_unit_interval hw
  have hgreen : green (chargedModeParameter j) (collarRadius z) (collarRadius w) =
      collarRadius z ^ 2 * collarRadius w ^ 2 * collarModeGreen j z w := by
    simpa only [modeRadialGreen, if_neg hj, chargedModeParameter,
      collarDepth_radius hz.le, collarDepth_radius hw.le] using
        modeRadialGreen_exact j hr.1 hs.1
  have hden : collarRadius z ^ 2 * collarRadius w ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hr.1.ne') (pow_ne_zero 2 hs.1.ne')
  rw [chargedDataDepthInitial, RadialHeatData.initialKernel,
    chargedRadialHeatData_tail_rows j hj b e he hT]
  change (collarGreenKernel (chargedModeParameter j) (collarRadius z) (collarRadius w) - _) / _ = _
  rw [collarGreenKernel, if_pos ⟨⟨hr.1, hr.2.le⟩, ⟨hs.1, hs.2.le⟩⟩,
    hgreen, sub_div, mul_div_cancel_left₀ _ hden]
  rfl

/-- The deep charged lower bound is now instantiated for the actual
positive spectral heat construction and every positive duration. The
basis is a genuine eigenbasis of the literal radial Green operator;
no small-time estimate or comparison hypothesis is an input. -/
theorem chargedDataDepthInitial_deep_lower {ι : Type*} (j : ℤ) (hj : j ≠ 0)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator (chargedModeParameter_pos j hj) (b i) = e i • b i)
    {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ z w : ℝ, (K : ℝ) ≤ z → (K : ℝ) ≤ w →
      |z - w| ≤ 1 → chargedGreenDeepConstant j 1 / 2 ≤
        chargedDataDepthInitial j hj b e he hT z w := by
  obtain ⟨K, hK, hLower⟩ := chargedDepthRemainder_deep_lower j hj
    (chargedTailMultiplier j hj b e he hT)
  refine ⟨K, hK, ?_⟩
  intro z w hz hw hdiff
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  rw [chargedDataDepthInitial_eq_remainder j hj b e he hT
    (by linarith : 0 < z) (by linarith : 0 < w)]
  exact hLower z w hz hw hdiff

end ChargedHeatRemainder

section AllChargedLiteralGreen

open Real MeasureTheory Set UV.RoughCurvature
open scoped BigOperators ENNReal

theorem fullCycle_connected {n : ℕ} (v : Fin (n + 1)) :
    Relation.ReflTransGen
      (chargedAdjacent (fun i : Fin (n + 1) => i) (fun i => i + 1)) 0 v := by
  induction v using Fin.induction with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih =>
    exact ih.tail ⟨i.castSucc, Or.inl ⟨rfl, Fin.coeSucc_eq_succ⟩⟩

theorem allChargedCycle_connected {n : ℕ} (mode : Fin (n + 1) → ℤ)
    (hmode : ∀ i, mode i ≠ 0) (v : Fin (n + 1)) :
    Relation.ReflTransGen
      (chargedAdjacent (cyclicChargedSource mode) (cyclicChargedTarget mode)) 0 v := by
  induction v using Fin.induction with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih =>
    exact ih.tail ⟨⟨i.castSucc, hmode i.castSucc⟩,
      Or.inl ⟨rfl, Fin.coeSucc_eq_succ⟩⟩

theorem allChargedBlock_subsingleton {n : ℕ} (mode : Fin (n + 1) → ℤ)
    (hmode : ∀ i, mode i ≠ 0) : Subsingleton (CyclicChargedBlock mode) := by
  have hzero (b : CyclicChargedBlock mode) : b = cyclicBlock mode 0 := by
    refine Quotient.inductionOn b ?_
    intro v
    exact (Quotient.sound (allChargedCycle_connected mode hmode v)).symm
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

theorem allChargedBlock_exponent {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) (hmode : ∀ i, mode i ≠ 0)
    (b : CyclicChargedBlock mode) :
    cyclicBlockExponent p mode b =
      (3 + (∑ i, p i) - 8 * ((n + 1 : ℕ) : ℝ)) / 3 := by
  letI := allChargedBlock_subsingleton mode hmode
  rw [cyclicBlockExponent_eq]
  have hsame (i : Fin (n + 1)) : cyclicBlock mode i = b := Subsingleton.elim _ _
  simp only [hsame, ite_true, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem nonempty_subsingleton_finset {B : Type*} [Subsingleton B]
    [DecidableEq B] (S : Finset B) (hS : S.Nonempty) (b : B) : S = {b} := by
  obtain ⟨x, hx⟩ := hS
  have hb : b ∈ S := by simpa only [Subsingleton.elim x b] using hx
  apply Finset.ext
  intro y
  constructor
  · intro _
    exact Finset.mem_singleton.mpr (Subsingleton.elim _ _)
  · intro hy
    exact (Finset.mem_singleton.mp hy).symm ▸ hb

/-- For every fixed all-charged sector, the single strict source power
inequality is exactly the finiteness criterion for the literal radial
Green composition. This includes its critical equality divergence. -/
theorem radialGreenWord_allCharged_finite_iff {n : ℕ}
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ)
    (hmode : ∀ i, mode i ≠ 0) :
    (∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
      ENNReal.ofReal (radialGreenWord p mode r)) ≠ ⊤ ↔
      (∑ i, p i) < 8 * ((n + 1 : ℕ) : ℝ) - 3 := by
  classical
  letI := allChargedBlock_subsingleton mode hmode
  letI : IsEmpty (CyclicNeutralEdge mode) := ⟨fun e => hmode e.val e.property⟩
  have hcost (S : Finset (CyclicChargedBlock mode)) (hS : S.Nonempty) :
      (∑ b ∈ S, cyclicBlockExponent p mode b) +
        ((Finset.univ.filter fun e : CyclicNeutralEdge mode =>
          cyclicBlock mode e.val ∈ S ∧ cyclicBlock mode (e.val + 1) ∈ S).card : ℝ) =
        (3 + (∑ i, p i) - 8 * ((n + 1 : ℕ) : ℝ)) / 3 := by
    rw [nonempty_subsingleton_finset S hS (cyclicBlock mode 0)]
    simp [allChargedBlock_exponent p mode hmode]
  rw [radialGreenWord_finite_iff_charged_components]
  constructor
  · intro h
    have hh := h {cyclicBlock mode 0} (Finset.singleton_nonempty _)
    rw [hcost _ (Finset.singleton_nonempty _)] at hh
    linarith
  · intro h S hS
    rw [hcost S hS]
    linarith

def fullCycleModel {n : ℕ} (c : ℝ) (p : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) → ℝ :=
  mixedModel c (fun i => (p i - 8) / 3) (fun i => i) (fun i => i + 1)
    (fun e : Empty => Empty.elim e) (fun e : Empty => Empty.elim e)

private theorem fullCycleModel_unit_subset_criterion {n : ℕ} (c : ℝ) (hc : 0 < c)
    (p : Fin (n + 1) → ℝ) :
    IntegrableOn (fullCycleModel c p) nonnegativeBlockDomain ↔
      ∀ S : Finset Unit, S.Nonempty →
        subsetCost
          (contractedExponent (fun i : Fin (n + 1) => (p i - 8) / 3)
            (fun _ : Fin (n + 1) => ()))
          (fun _ : Empty => ()) (fun _ : Empty => ()) S < 0 := by
  exact integrableOn_mixedModel_iff_subset_cost_negative
    (V := Fin (n + 1)) (B := Unit) (C := Fin (n + 1)) (Z := Empty)
    c hc (fun i : Fin (n + 1) => (p i - 8) / 3)
    (fun _ : Fin (n + 1) => ()) (fun _ : Unit => (0 : Fin (n + 1)))
    (fun b : Unit => Subsingleton.elim _ b)
    (fun i : Fin (n + 1) => i) (fun i : Fin (n + 1) => i + 1)
    (fun e : Empty => Empty.elim e) (fun e : Empty => Empty.elim e)
    (fun _ : Fin (n + 1) => rfl) (fun v : Fin (n + 1) => fullCycle_connected v)

private theorem fullCycleModel_unit_subset_cost {n : ℕ} (p : Fin (n + 1) → ℝ)
    (S : Finset Unit) (hS : S.Nonempty) :
    subsetCost
      (contractedExponent (fun i : Fin (n + 1) => (p i - 8) / 3)
        (fun _ : Fin (n + 1) => ()))
      (fun _ : Empty => ()) (fun _ : Empty => ()) S =
      (3 + (∑ i, p i) - 8 * ((n + 1 : ℕ) : ℝ)) / 3 := by
  rw [nonempty_subsingleton_finset S hS ()]
  simp only [subsetCost, Finset.sum_singleton, contractedExponent, ite_true,
    Fintype.sum_empty, add_zero]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem fullCycleModel_integrable_iff {n : ℕ} (c : ℝ) (hc : 0 < c)
    (p : Fin (n + 1) → ℝ) :
    IntegrableOn (fullCycleModel c p) nonnegativeBlockDomain ↔
      (∑ i, p i) < 8 * ((n + 1 : ℕ) : ℝ) - 3 := by
  rw [fullCycleModel_unit_subset_criterion c hc p]
  constructor
  · intro h'
    have hh := h' {()} (Finset.singleton_nonempty _)
    rw [fullCycleModel_unit_subset_cost p _ (Finset.singleton_nonempty _)] at hh
    linarith
  · intro h' S hS
    rw [fullCycleModel_unit_subset_cost p S hS]
    linarith

def allChargedVertexConstant {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ :=
  ∏ i, (3 : ℝ) ^ |(p i - 8) / 3|

theorem allChargedVertexConstant_pos {n : ℕ} (p : Fin (n + 1) → ℝ) :
    0 < allChargedVertexConstant p :=
  Finset.prod_pos fun _ _ => rpow_pos_of_pos (by norm_num) _

/-- The majorant has a common radial model for every integer mode
assignment. All mode dependence is confined to the actual angular
Green amplitudes. -/
theorem depthGreenWord_allCharged_upper {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) (hmode : ∀ i, mode i ≠ 0)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ nonnegativeBlockDomain) :
    depthGreenWord p mode x ≤
      (allChargedVertexConstant p * ∏ i, angularWeight (mode i)) * fullCycleModel 1 p x := by
  have h := mixedGreenKernel_upper (fun i => (p i - 8) / 3) mode
    (fun i => i) (fun i => i + 1)
    (fun e : Empty => Empty.elim e) (fun e : Empty => Empty.elim e) hmode hx
  have hweight : (∏ i, angularWeight (mode i)) = ∏ i, (2 * |(mode i : ℝ)|)⁻¹ := by
    apply Finset.prod_congr rfl
    intro i _
    exact if_neg (hmode i)
  rw [hweight]
  simpa only [mixedGreenKernel, depthGreenWord, depthVertexWeight,
    Fintype.prod_empty, mul_one, mixedGreenUpperConstant, fullCycleModel,
    allChargedVertexConstant] using h

theorem radialGreenWord_allCharged_uniform_majorant {n : ℕ}
    (p : Fin (n + 1) → ℝ) (hp : (∑ i, p i) < 8 * ((n + 1 : ℕ) : ℝ) - 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ mode : Fin (n + 1) → ℤ, (∀ i, mode i ≠ 0) →
      (∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
        ENNReal.ofReal (radialGreenWord p mode r)) ≤
        ENNReal.ofReal (M * ∏ i, angularWeight (mode i)) := by
  have hInt := (fullCycleModel_integrable_iff 1 (by norm_num) p).mpr hp
  have hnonneg : ∀ᵐ x ∂(volume.restrict
      (nonnegativeBlockDomain : Set (Fin (n + 1) → ℝ))), 0 ≤ fullCycleModel 1 p x := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ici)] with x hx
    exact (mixedModel_pos 1 (fun i => (p i - 8) / 3) (fun i => i) (fun i => i + 1)
      (fun e : Empty => Empty.elim e) (fun e : Empty => Empty.elim e) hx).le
  let I : ℝ := ∫ x in nonnegativeBlockDomain, fullCycleModel 1 p x
  have hI : 0 ≤ I := integral_nonneg_of_ae hnonneg
  refine ⟨allChargedVertexConstant p * I,
    mul_nonneg (allChargedVertexConstant_pos p).le hI, ?_⟩
  intro mode hmode
  have hA : 0 ≤ allChargedVertexConstant p * ∏ i, angularWeight (mode i) :=
    mul_nonneg (allChargedVertexConstant_pos p).le
      (Finset.prod_nonneg fun i _ => angularWeight_nonneg _)
  rw [radialGreenWord_lintegral_eq_depthGreenWord]
  change (∫⁻ z in (positiveBlockDomain : Set (Fin (n + 1) → ℝ)),
    ENNReal.ofReal (depthGreenWord p mode z)) ≤ _
  rw [restrict_positiveBlockDomain]
  calc
    _ ≤ ∫⁻ x in nonnegativeBlockDomain,
        ENNReal.ofReal ((allChargedVertexConstant p * ∏ i, angularWeight (mode i)) *
          fullCycleModel 1 p x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem
        (MeasurableSet.univ_pi fun _ => measurableSet_Ici)] with x hx
      exact ENNReal.ofReal_le_ofReal (depthGreenWord_allCharged_upper p mode hmode hx)
    _ = ENNReal.ofReal ((allChargedVertexConstant p * ∏ i, angularWeight (mode i)) * I) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul _)
        (hnonneg.mono fun _ hx => mul_nonneg hA hx), integral_const_mul]
    _ = _ := by congr 1; ring

abbrev AllChargedSector {n : ℕ} (σ : Fin (n + 1) → ℤ) :=
  {m : ℤ // ∀ i, m + σ i ≠ 0}

/-- For at least two intervals, the entire sum of all-charged literal
Green sectors is finite under the single radial power inequality. The
exceptional zero-mode sectors retain their separate subset tests. -/
theorem allChargedRadialSum_finite {n : ℕ} (p : Fin (n + 2) → ℝ)
    (σ : Fin (n + 2) → ℤ) (hp : (∑ i, p i) < 8 * ((n + 2 : ℕ) : ℝ) - 3) :
    (∑' m : AllChargedSector σ,
      ∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 2) => Ioo (0 : ℝ) 1),
        ENNReal.ofReal (radialGreenWord p (fun i => m.val + σ i) r)) ≠ ⊤ := by
  obtain ⟨M, _hM, hbound⟩ := radialGreenWord_allCharged_uniform_majorant p hp
  have hs : Summable (fun m : AllChargedSector σ => ∏ i, angularWeight (m.val + σ i)) := by
    simpa only [Function.comp_def] using
      (summable_angularWeight_shift_product σ).comp_injective Subtype.val_injective
  exact ne_top_of_le_ne_top (hs.mul_left M).tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum fun m => hbound (fun i => m.val + σ i) m.property)

def exceptionalAngularModes {n : ℕ} (σ : Fin (n + 1) → ℤ) : Finset ℤ :=
  Finset.univ.image (fun i => -σ i)

theorem mem_exceptionalAngularModes {n : ℕ} (σ : Fin (n + 1) → ℤ) (m : ℤ) :
    m ∈ exceptionalAngularModes σ ↔ ∃ i, m + σ i = 0 := by
  constructor
  · intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, by omega⟩
  · rintro ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by omega⟩

theorem exists_allChargedSector {n : ℕ} (σ : Fin (n + 1) → ℤ) :
    ∃ m : ℤ, ∀ i, m + σ i ≠ 0 := by
  refine ⟨1 + ∑ i, |σ i|, ?_⟩
  intro i
  have hsum := Finset.single_le_sum (f := fun k : Fin (n + 1) => |σ k|)
    (fun k _ => abs_nonneg (σ k)) (Finset.mem_univ i)
  dsimp only at hsum
  have hlo := neg_abs_le (σ i)
  omega

def cyclicNeutralSubsetCondition {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) : Prop :=
  ∀ S : Finset (CyclicChargedBlock mode), S.Nonempty →
    (∑ b ∈ S, cyclicBlockExponent p mode b) +
      ((Finset.univ.filter fun e : CyclicNeutralEdge mode =>
        cyclicBlock mode e.val ∈ S ∧ cyclicBlock mode (e.val + 1) ∈ S).card : ℝ) < 0

def radialSectorMass {n : ℕ} (p : Fin (n + 1) → ℝ)
    (σ : Fin (n + 1) → ℤ) (m : ℤ) : ℝ≥0∞ :=
  ∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
    ENNReal.ofReal (radialGreenWord p (fun i => m + σ i) r)

theorem radialSectorMass_finite_iff {n : ℕ} (p : Fin (n + 1) → ℝ)
    (σ : Fin (n + 1) → ℤ) (m : ℤ) :
    radialSectorMass p σ m ≠ ⊤ ↔ cyclicNeutralSubsetCondition p (fun i => m + σ i) :=
  radialGreenWord_finite_iff_charged_components p (fun i => m + σ i)

/-- The complete angular sum of the literal Green composition, for at
least two intervals. The exceptional modes form the actual finite set
of negatives of the routing shifts, and each retains the full indexed
neutral-edge subset criterion. No uniform bound over those exceptional
modes is assumed. -/
theorem totalRadialGreen_finite_iff {n : ℕ} (p : Fin (n + 2) → ℝ)
    (σ : Fin (n + 2) → ℤ) :
    (∑' m : ℤ, radialSectorMass p σ m) ≠ ⊤ ↔
      ((∑ i, p i) < 8 * ((n + 2 : ℕ) : ℝ) - 3) ∧
        ∀ m ∈ exceptionalAngularModes σ,
          cyclicNeutralSubsetCondition p (fun i => m + σ i) := by
  classical
  constructor
  · intro hsum
    have hfinite (m : ℤ) : radialSectorMass p σ m ≠ ⊤ :=
      ENNReal.ne_top_of_tsum_ne_top hsum m
    obtain ⟨m, hm⟩ := exists_allChargedSector σ
    refine ⟨(radialGreenWord_allCharged_finite_iff p (fun i => m + σ i) hm).mp
      (hfinite m), ?_⟩
    intro m _
    exact (radialSectorMass_finite_iff p σ m).mp (hfinite m)
  · rintro ⟨hp, hexceptional⟩
    have hcharged : (∑' m : AllChargedSector σ, radialSectorMass p σ m.val) ≠ ⊤ :=
      allChargedRadialSum_finite p σ hp
    have hfiniteSet : Set.Finite {m : ℤ | ¬∀ i, m + σ i ≠ 0} := by
      apply (exceptionalAngularModes σ).finite_toSet.subset
      intro m hm
      apply (mem_exceptionalAngularModes σ m).mpr
      change ¬∀ i, m + σ i ≠ 0 at hm
      push_neg at hm
      exact hm
    letI : Fintype {m : ℤ // ¬∀ i, m + σ i ≠ 0} := hfiniteSet.fintype
    have hneutral : (∑' m : {m : ℤ // ¬∀ i, m + σ i ≠ 0},
        radialSectorMass p σ m.val) ≠ ⊤ := by
      rw [tsum_fintype]
      apply ENNReal.sum_ne_top.mpr
      intro m _
      apply (radialSectorMass_finite_iff p σ m.val).mpr
      apply hexceptional m.val
      apply (mem_exceptionalAngularModes σ m.val).mpr
      have hm := m.property
      push_neg at hm
      exact hm
    have hsplit :
        (∑' m : AllChargedSector σ, radialSectorMass p σ m.val) +
          (∑' m : {m : ℤ // ¬∀ i, m + σ i ≠ 0}, radialSectorMass p σ m.val) =
            ∑' m : ℤ, radialSectorMass p σ m :=
      ENNReal.summable.tsum_add_tsum_compl ENNReal.summable
    rw [← hsplit]
    exact ENNReal.add_ne_top.mpr ⟨hcharged, hneutral⟩


end AllChargedLiteralGreen

section ActualAngularFamily

open Real Set MeasureTheory UV.CollarEigenmode UV.ExpandedNeutralRadial
open UV.ExpandedPositiveHeatGreen UV.RoughCurvature
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ENNReal BigOperators

/-- A genuine complete orthonormal eigenbasis of a specified literal
radial Green operator. Eigenvalues and eigenvectors are constrained by
that concrete operator; no analytic estimate is supplied as a field. -/
structure RadialGreenBasis (G : RealRadialL2 →L[ℝ] RealRadialL2) where
  index : Type
  basis : HilbertBasis index ℝ RealRadialL2
  eigenvalue : index → ℝ
  eigenvector : ∀ i, G (basis i) = eigenvalue i • basis i

abbrev NonzeroAngularMode := {j : ℤ // j ≠ 0}

structure NormalWordSpectra where
  neutral : RadialGreenBasis neutralGreenOperator
  charged : (j : NonzeroAngularMode) →
    RadialGreenBasis (greenOperator (chargedModeParameter_pos j.val j.property))

/-- All the spectral data used below exist for the actual charged and
neutral Green operators. This follows from their already constructed
compact symmetric inverses, rather than an assumed mode model. -/
theorem normalWordSpectra_nonempty : Nonempty NormalWordSpectra := by
  classical
  obtain ⟨ι, b, e, _, he, _⟩ := neutralOperator_eigenbasis
  have hcharged (j : NonzeroAngularMode) :
      Nonempty (RadialGreenBasis (greenOperator (chargedModeParameter_pos j.val j.property))) := by
    obtain ⟨κ, c, f, hf⟩ := greenOperator_eigenbasis (chargedModeParameter_pos j.val j.property)
    exact ⟨⟨κ, c, f, hf⟩⟩
  exact ⟨⟨⟨ι, b, e, he⟩, fun j => Classical.choice (hcharged j)⟩⟩

def canonicalNormalWordSpectra : NormalWordSpectra :=
  Classical.choice normalWordSpectra_nonempty

def NormalWordSpectra.neutralData (S : NormalWordSpectra) :
    RadialHeatData S.neutral.index :=
  neutralRadialHeatData S.neutral.basis S.neutral.eigenvalue S.neutral.eigenvector

def NormalWordSpectra.chargedData (S : NormalWordSpectra) (j : ℤ) (hj : j ≠ 0) :
    RadialHeatData (S.charged ⟨j, hj⟩).index :=
  chargedRadialHeatData (chargedModeParameter_pos j hj) (S.charged ⟨j, hj⟩).basis
    (S.charged ⟨j, hj⟩).eigenvalue (S.charged ⟨j, hj⟩).eigenvector

def NormalWordSpectra.modePackage (S : NormalWordSpectra) (j : ℤ) :
    Σ ι : Type, RadialHeatData ι :=
  if hj : j = 0 then ⟨S.neutral.index, S.neutralData⟩
  else ⟨(S.charged ⟨j, hj⟩).index, S.chargedData j hj⟩

theorem NormalWordSpectra.modePackage_zero (S : NormalWordSpectra)
    (j : ℤ) (hj : j = 0) :
    S.modePackage j = ⟨S.neutral.index, S.neutralData⟩ := by
  unfold NormalWordSpectra.modePackage
  exact dif_pos hj

theorem NormalWordSpectra.modePackage_nonzero (S : NormalWordSpectra)
    (j : ℤ) (hj : j ≠ 0) :
    S.modePackage j = ⟨(S.charged ⟨j, hj⟩).index, S.chargedData j hj⟩ := by
  unfold NormalWordSpectra.modePackage
  exact dif_neg hj

def NormalWordSpectra.index (S : NormalWordSpectra) (j : ℤ) : Type :=
  (S.modePackage j).1

def NormalWordSpectra.data (S : NormalWordSpectra) (j : ℤ) : RadialHeatData (S.index j) :=
  (S.modePackage j).2

/-- Literal radial normalization for the actual angular heat family,
including the outer Dirichlet endpoint. -/
theorem data_kernel_eq_modeRadialGreen_closed (S : NormalWordSpectra) (j : ℤ)
    {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    (S.data j).kernel r s = modeRadialGreen j r s := by
  change (S.modePackage j).2.kernel r s = _
  by_cases hj : j = 0
  · rw [S.modePackage_zero j hj]
    change neutralKernel r s = modeRadialGreen j r s
    rw [modeRadialGreen, if_pos hj, neutralKernel, if_pos ⟨hr, hs⟩]
  · rw [S.modePackage_nonzero j hj]
    change collarGreenKernel (chargedModeParameter j) r s = modeRadialGreen j r s
    rw [collarGreenKernel, if_pos ⟨hr, hs⟩, modeRadialGreen, if_neg hj]
    rfl

theorem data_kernel_eq_modeRadialGreen (S : NormalWordSpectra) (j : ℤ)
    {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (S.data j).kernel r s = modeRadialGreen j r s :=
  data_kernel_eq_modeRadialGreen_closed S j ⟨hr.1, hr.2.le⟩ ⟨hs.1, hs.2.le⟩

def modeHeatKernel (S : NormalWordSpectra) (j : ℤ) (t r s : ℝ) : ℝ :=
  (S.data j).heatKernel t r s

def modeInitialKernel (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (j : ℤ) (r s : ℝ) : ℝ := (S.data j).initialKernel hT r s

def modeDepthInitial (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (j : ℤ) (z w : ℝ) : ℝ :=
  modeInitialKernel S hT j (collarRadius z) (collarRadius w) /
    (collarRadius z ^ 2 * collarRadius w ^ 2)

theorem modeHeatKernel_measurable (S : NormalWordSpectra) (j : ℤ) :
    Measurable (fun p : ℝ × (ℝ × ℝ) => modeHeatKernel S j p.1 p.2.1 p.2.2) :=
  (S.data j).heatKernel_measurable

theorem modeInitialKernel_measurable (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (j : ℤ) : Measurable (fun p : ℝ × ℝ => modeInitialKernel S hT j p.1 p.2) :=
  (S.data j).measurable.sub ((S.data j).tailKernel_continuous hT).measurable

theorem measurable_collarRadius : Measurable collarRadius := by
  unfold collarRadius
  fun_prop

theorem modeDepthInitial_measurable (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (j : ℤ) : Measurable (fun p : ℝ × ℝ => modeDepthInitial S hT j p.1 p.2) := by
  unfold modeDepthInitial
  exact ((modeInitialKernel_measurable S hT j).comp
    ((measurable_collarRadius.comp measurable_fst).prodMk
      (measurable_collarRadius.comp measurable_snd))).div
    (((measurable_collarRadius.comp measurable_fst).pow_const 2).mul
      ((measurable_collarRadius.comp measurable_snd).pow_const 2))

theorem collarRadius_mem_Ioc {z : ℝ} (hz : 0 ≤ z) :
    collarRadius z ∈ Ioc (0 : ℝ) 1 := by
  rcases hz.eq_or_lt with h | h
  · subst z
    norm_num [collarRadius]
  · have hr := collarRadius_in_unit_interval h
    exact ⟨hr.1, hr.2.le⟩

theorem modeInitialKernel_bounds (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (j : ℤ) {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 ≤ modeInitialKernel S hT j r s ∧ modeInitialKernel S hT j r s ≤ modeRadialGreen j r s := by
  have h := (S.data j).initialKernel_bounds hT hr hs
  rw [data_kernel_eq_modeRadialGreen_closed S j hr hs] at h
  exact h

theorem modeDepthInitial_bounds (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (j : ℤ) {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ modeDepthInitial S hT j z w ∧ modeDepthInitial S hT j z w ≤ collarModeGreen j z w := by
  have hr := collarRadius_mem_Ioc hz
  have hs := collarRadius_mem_Ioc hw
  have hd : 0 < collarRadius z ^ 2 * collarRadius w ^ 2 :=
    mul_pos (pow_pos hr.1 2) (pow_pos hs.1 2)
  have hb := modeInitialKernel_bounds S hT j hr hs
  rw [modeRadialGreen_exact j hr.1 hs.1, collarDepth_radius hz, collarDepth_radius hw] at hb
  refine ⟨div_nonneg hb.1 hd.le, ?_⟩
  apply (div_le_iff₀ hd).mpr
  exact hb.2.trans_eq (mul_comm _ _)

theorem modeDepthInitial_neutral (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (z w : ℝ) : modeDepthInitial S hT 0 z w =
      neutralDepthInitial S.neutral.basis S.neutral.eigenvalue S.neutral.eigenvector hT z w := by
  change (S.modePackage 0).2.initialKernel hT (collarRadius z) (collarRadius w) / _ = _
  rw [S.modePackage_zero 0 rfl]
  rfl

theorem modeDepthInitial_charged (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (j : ℤ) (hj : j ≠ 0) (z w : ℝ) : modeDepthInitial S hT j z w =
      chargedDataDepthInitial j hj (S.charged ⟨j, hj⟩).basis
        (S.charged ⟨j, hj⟩).eigenvalue (S.charged ⟨j, hj⟩).eigenvector hT z w := by
  change (S.modePackage j).2.initialKernel hT (collarRadius z) (collarRadius w) / _ = _
  rw [S.modePackage_nonzero j hj]
  rfl

theorem modeDepthInitial_charged_deep_lower (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (j : ℤ) (hj : j ≠ 0) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ z w : ℝ, (K : ℝ) ≤ z → (K : ℝ) ≤ w → |z - w| ≤ 1 →
      chargedGreenDeepConstant j 1 / 2 ≤ modeDepthInitial S hT j z w := by
  simpa only [modeDepthInitial_charged S hT j hj] using
    chargedDataDepthInitial_deep_lower j hj (S.charged ⟨j, hj⟩).basis
      (S.charged ⟨j, hj⟩).eigenvalue (S.charged ⟨j, hj⟩).eigenvector hT

theorem modeDepthInitial_neutral_deep_lower (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ z w : ℝ, (K : ℝ) ≤ z → (K : ℝ) ≤ w →
      (1 / 2 : ℝ) * min z w ≤ modeDepthInitial S hT 0 z w := by
  simpa only [modeDepthInitial_neutral S hT] using
    neutralDepthInitial_deep_lower S.neutral.basis S.neutral.eigenvalue S.neutral.eigenvector hT

end ActualAngularFamily

section ActualDepthCriterion

open Real MeasureTheory Set UV.RoughCurvature
open scoped BigOperators ENNReal

private theorem measurable_cyclic_radial_pair {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun z : Fin (n + 1) → ℝ => (z i, z (i + 1))) :=
  (measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1))

def depthInitialWord {n : ℕ} (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) (z : Fin (n + 1) → ℝ) : ℝ :=
  (∏ i, depthVertexWeight (p i) (z i)) *
    ∏ i, modeDepthInitial S hT (mode i) (z i) (z (i + 1))

theorem measurable_depthInitialWord {n : ℕ} (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    Measurable (depthInitialWord S hT p mode) := by
  have hK (i : Fin (n + 1)) : Measurable (fun z : Fin (n + 1) → ℝ =>
      modeDepthInitial S hT (mode i) (z i) (z (i + 1))) :=
    Measurable.comp
      (g := fun q : ℝ × ℝ => modeDepthInitial S hT (mode i) q.1 q.2)
      (f := fun z : Fin (n + 1) → ℝ => (z i, z (i + 1)))
      (modeDepthInitial_measurable S hT (mode i)) (measurable_cyclic_radial_pair i)
  unfold depthInitialWord
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun i _ =>
      (measurable_depthVertexWeight (p i)).comp (measurable_pi_apply i)
  · exact Finset.measurable_prod
      (f := fun i (z : Fin (n + 1) → ℝ) =>
        modeDepthInitial S hT (mode i) (z i) (z (i + 1)))
      Finset.univ (fun i _ => hK i)

theorem depthInitialWord_nonneg {n : ℕ} (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) {z : Fin (n + 1) → ℝ}
    (hz : z ∈ nonnegativeBlockDomain) : 0 ≤ depthInitialWord S hT p mode z := by
  have hz0 (i : Fin (n + 1)) : 0 ≤ z i := hz i (mem_univ i)
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i _ => rpow_nonneg (by linarith [hz0 i]) _
  · exact Finset.prod_nonneg fun i _ =>
      (modeDepthInitial_bounds S hT (mode i) (hz i (mem_univ i))
        (hz (i + 1) (mem_univ (i + 1)))).1

theorem depthInitialWord_upper {n : ℕ} (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) {z : Fin (n + 1) → ℝ}
    (hz : z ∈ nonnegativeBlockDomain) :
    depthInitialWord S hT p mode z ≤ depthGreenWord p mode z := by
  have hz0 (i : Fin (n + 1)) : 0 ≤ z i := hz i (mem_univ i)
  apply mul_le_mul_of_nonneg_left
  · exact Finset.prod_le_prod
      (fun i _ => (modeDepthInitial_bounds S hT (mode i) (hz i (mem_univ i))
        (hz (i + 1) (mem_univ (i + 1)))).1)
      (fun i _ => (modeDepthInitial_bounds S hT (mode i) (hz i (mem_univ i))
        (hz (i + 1) (mem_univ (i + 1)))).2)
  · exact Finset.prod_nonneg fun i _ => rpow_nonneg (by linarith [hz0 i]) _

theorem depthInitialWord_eq_finiteDuration {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    depthInitialWord S hT p mode =
      finiteDurationDepthKernel (fun i => (p i - 8) / 3)
        (fun e : CyclicChargedEdge mode => modeDepthInitial S hT (mode e.val))
        (fun _ : CyclicNeutralEdge mode => modeDepthInitial S hT 0)
        (cyclicChargedSource mode) (cyclicChargedTarget mode)
        (fun e : CyclicNeutralEdge mode => e.val) (fun e => e.val + 1) := by
  funext z
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun i => mode i = 0)
    (fun i => modeDepthInitial S hT (mode i) (z i) (z (i + 1)))
  have hzero : (∏ e : CyclicNeutralEdge mode,
      modeDepthInitial S hT (mode e.val) (z e.val) (z (e.val + 1))) =
      ∏ e : CyclicNeutralEdge mode, modeDepthInitial S hT 0 (z e.val) (z (e.val + 1)) := by
    apply Finset.prod_congr rfl
    intro e _
    rw [e.property]
  unfold depthInitialWord finiteDurationDepthKernel depthVertexWeight
    cyclicChargedSource cyclicChargedTarget
  rw [← hsplit, hzero]
  ring

/-- All hypotheses of the deep-box transfer are now proved for the
actual charged and neutral finite-duration kernels. Each finite edge
set has a common natural depth threshold. -/
theorem depthInitialWord_integrable_iff {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    IntegrableOn (depthInitialWord S hT p mode) nonnegativeBlockDomain ↔
      cyclicNeutralSubsetCondition p mode := by
  classical
  choose Kc _hc hcharged using fun e : CyclicChargedEdge mode =>
    modeDepthInitial_charged_deep_lower S hT (mode e.val) e.property
  obtain ⟨K0, hK0, hneutral⟩ := modeDepthInitial_neutral_deep_lower S hT
  let K : ℕ := K0 + ∑ e, Kc e
  have hK : 1 ≤ K := by dsimp only [K]; omega
  have hK0le : K0 ≤ K := by dsimp only [K]; omega
  have hKcle (e : CyclicChargedEdge mode) : Kc e ≤ K := by
    have he := Finset.single_le_sum (f := Kc) (fun i _ => Nat.zero_le (Kc i))
      (Finset.mem_univ e)
    dsimp only [K]
    omega
  have hmeas := measurable_depthInitialWord S hT p mode
  rw [depthInitialWord_eq_finiteDuration S hT p mode] at hmeas
  have hnonneg : ∀ x ∈ nonnegativeBlockDomain,
      0 ≤ finiteDurationDepthKernel (fun i => (p i - 8) / 3)
        (fun e : CyclicChargedEdge mode => modeDepthInitial S hT (mode e.val))
        (fun _ : CyclicNeutralEdge mode => modeDepthInitial S hT 0)
        (cyclicChargedSource mode) (cyclicChargedTarget mode)
        (fun e : CyclicNeutralEdge mode => e.val) (fun e => e.val + 1) x := by
    intro x hx
    rw [← depthInitialWord_eq_finiteDuration S hT p mode]
    exact depthInitialWord_nonneg S hT p mode hx
  have hupper : ∀ x ∈ nonnegativeBlockDomain,
      finiteDurationDepthKernel (fun i => (p i - 8) / 3)
        (fun e : CyclicChargedEdge mode => modeDepthInitial S hT (mode e.val))
        (fun _ : CyclicNeutralEdge mode => modeDepthInitial S hT 0)
        (cyclicChargedSource mode) (cyclicChargedTarget mode)
        (fun e : CyclicNeutralEdge mode => e.val) (fun e => e.val + 1) x ≤
      mixedGreenKernel (fun i => (p i - 8) / 3)
        (fun e : CyclicChargedEdge mode => mode e.val)
        (cyclicChargedSource mode) (cyclicChargedTarget mode)
        (fun e : CyclicNeutralEdge mode => e.val) (fun e => e.val + 1) x := by
    intro x hx
    rw [← depthInitialWord_eq_finiteDuration S hT p mode,
      ← depthGreenWord_eq_mixedGreenKernel p mode]
    exact depthInitialWord_upper S hT p mode hx
  have h := finiteDurationDepthKernel_integrable_iff (fun i => (p i - 8) / 3)
    (fun e : CyclicChargedEdge mode => mode e.val)
    (cyclicChargedSource mode) (cyclicChargedTarget mode)
    (fun e : CyclicNeutralEdge mode => e.val) (fun e => e.val + 1)
    (fun e => e.property)
    (fun e : CyclicChargedEdge mode => modeDepthInitial S hT (mode e.val))
    (fun _ : CyclicNeutralEdge mode => modeDepthInitial S hT 0)
    hmeas hnonneg hupper K hK
    (fun e : CyclicChargedEdge mode => chargedGreenDeepConstant (mode e.val) 1 / 2)
    (fun _ : CyclicNeutralEdge mode => (1 / 2 : ℝ))
    (fun e => div_pos (chargedGreenDeepConstant_pos (mode e.val) e.property 1) (by norm_num))
    (fun _ => by norm_num)
    (fun e z w hz hw hdiff => hcharged e z w
      ((show (Kc e : ℝ) ≤ (K : ℝ) by exact_mod_cast hKcle e).trans hz)
      ((show (Kc e : ℝ) ≤ (K : ℝ) by exact_mod_cast hKcle e).trans hw) hdiff)
    (fun _ z w hz hw => hneutral z w
      ((show (K0 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK0le).trans hz)
      ((show (K0 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK0le).trans hw))
  rw [← depthInitialWord_eq_finiteDuration S hT p mode] at h
  simpa only [cyclicNeutralSubsetCondition, subsetCost_eq_sum_add_internal_edge_count,
    cyclicBlockExponent, cyclicBlock] using h

theorem depthInitialWord_finite_iff {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    (∫⁻ z in positiveBlockDomain, ENNReal.ofReal (depthInitialWord S hT p mode z)) ≠ ⊤ ↔
      cyclicNeutralSubsetCondition p mode := by
  rw [restrict_positiveBlockDomain]
  rw [lintegral_ofReal_ne_top_iff_integrable
    (measurable_depthInitialWord S hT p mode).aestronglyMeasurable]
  · exact depthInitialWord_integrable_iff S hT p mode
  · filter_upwards [ae_restrict_mem
      (MeasurableSet.univ_pi fun _ : Fin (n + 1) => measurableSet_Ici)] with z hz
    exact depthInitialWord_nonneg S hT p mode hz

end ActualDepthCriterion

section ActualRadialCriterion

open Real MeasureTheory Set UV.RoughCurvature
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped BigOperators ENNReal

private instance radialCriterion_radialFinite : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

def radialInitialWord {n : ℕ} (S : NormalWordSpectra) {T : ℝ} (hT : 0 < T)
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) (r : Fin (n + 1) → ℝ) : ℝ :=
  ∏ i, (r i) ^ (-p i) * modeInitialKernel S hT (mode i) (r i) (r (i + 1))

theorem modeInitialKernel_radial_factorization (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (j : ℤ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    modeInitialKernel S hT j r s =
      r ^ 2 * s ^ 2 * modeDepthInitial S hT j (collarDepth r) (collarDepth s) := by
  rw [modeDepthInitial, collarRadius_depth hr, collarRadius_depth hs]
  field_simp [hr.ne', hs.ne']

theorem radialInitialWord_factorization {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ)
    (r : Fin (n + 1) → ℝ) (hr : ∀ i, 0 < r i) :
    radialInitialWord S hT p mode r =
      (∏ i, (r i) ^ (4 - p i)) *
        ∏ i, modeDepthInitial S hT (mode i) (collarDepth (r i)) (collarDepth (r (i + 1))) := by
  have hcyc : (∏ i, (r (i + 1)) ^ 2) = ∏ i, (r i) ^ 2 :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin (n + 1))) (fun i => (r i) ^ 2)
  unfold radialInitialWord
  simp_rw [modeInitialKernel_radial_factorization S hT _ (hr _) (hr _),
    Finset.prod_mul_distrib]
  rw [hcyc]
  have hvertex (i : Fin (n + 1)) :
      (r i) ^ (-p i) * ((r i) ^ 2 * (r i) ^ 2) = (r i) ^ (4 - p i) := by
    rw [← Real.rpow_natCast (r i) 2, ← Real.rpow_add (hr i), ← Real.rpow_add (hr i)]
    congr 1
    ring
  calc
    _ = (∏ i, (r i) ^ (-p i) * ((r i) ^ 2 * (r i) ^ 2)) *
        ∏ i, modeDepthInitial S hT (mode i) (collarDepth (r i)) (collarDepth (r (i + 1))) := by
      simp only [Finset.prod_mul_distrib]
      ring
    _ = _ := by simp_rw [hvertex]

theorem radialInitialWord_lintegral_eq_depthInitialWord {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    (∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
      ENNReal.ofReal (radialInitialWord S hT p mode r)) =
        ∫⁻ z in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioi (0 : ℝ)),
          ENNReal.ofReal (depthInitialWord S hT p mode z) := by
  let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun z =>
    ∏ i, ENNReal.ofReal (modeDepthInitial S hT (mode i) (z i) (z (i + 1)))
  have hF : Measurable F :=
    Finset.measurable_prod _ fun i _ =>
      ((modeDepthInitial_measurable S hT (mode i)).comp
        (measurable_cyclic_radial_pair i)).ennreal_ofReal
  calc
    _ = ∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
        (∏ i, ENNReal.ofReal ((r i) ^ (4 - p i))) * F (fun i => collarDepth (r i)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)] with r hr
      have hrpos (i) : 0 < r i := (hr i (mem_univ i)).1
      have hd (i) : 0 ≤ collarDepth (r i) :=
        (collarDepth_in_positive_halfline (hr i (mem_univ i))).le
      rw [radialInitialWord_factorization S hT p mode r hrpos,
        ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => rpow_nonneg (hrpos i).le _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => rpow_nonneg (hrpos i).le _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ =>
          (modeDepthInitial_bounds S hT (mode i) (hd i) (hd (i + 1))).1)]
    _ = _ := product_radial_change_unweighted p F hF
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with z hz
      have hz0 (i) : 0 ≤ z i := (hz i (mem_univ i)).le
      have hw (i) : 0 ≤ depthVertexWeight (p i) (z i) :=
        rpow_nonneg (by linarith [hz0 i]) _
      rw [depthInitialWord, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hw i),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hw i),
        ENNReal.ofReal_prod_of_nonneg (fun i _ =>
          (modeDepthInitial_bounds S hT (mode i) (hz0 i) (hz0 (i + 1))).1)]

theorem radialInitialWord_finite_iff {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    (∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
      ENNReal.ofReal (radialInitialWord S hT p mode r)) ≠ ⊤ ↔
        cyclicNeutralSubsetCondition p mode := by
  rw [radialInitialWord_lintegral_eq_depthInitialWord]
  exact depthInitialWord_finite_iff S hT p mode

theorem radialInitialWord_upper {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ)
    {r : Fin (n + 1) → ℝ} (hr : r ∈ Set.pi Set.univ (fun _ => Ioo (0 : ℝ) 1)) :
    radialInitialWord S hT p mode r ≤ radialGreenWord p mode r := by
  have h (i) := modeInitialKernel_bounds S hT (mode i)
    ⟨(hr i (mem_univ i)).1, (hr i (mem_univ i)).2.le⟩
    ⟨(hr (i + 1) (mem_univ (i + 1))).1, (hr (i + 1) (mem_univ (i + 1))).2.le⟩
  exact Finset.prod_le_prod
    (fun i _ => mul_nonneg (rpow_nonneg (hr i (mem_univ i)).1.le _) (h i).1)
    (fun i _ => mul_le_mul_of_nonneg_left (h i).2 (rpow_nonneg (hr i (mem_univ i)).1.le _))

theorem radialMeasure_pi {V : Type*} [Fintype V] :
    Measure.pi (fun _ : V => radialMeasure) =
      (volume : Measure (V → ℝ)).restrict (Set.pi Set.univ (fun _ : V => Ioo (0 : ℝ) 1)) := by
  simp only [radial_measure_eq_open, volume_pi, Measure.restrict_pi_pi]

def radialWordWeight {n : ℕ} (p : Fin (n + 1) → ℝ) (r : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal ((r i) ^ (-p i))

theorem measurable_radialWordWeight {n : ℕ} (p : Fin (n + 1) → ℝ) :
    Measurable (radialWordWeight p) := by
  apply Finset.measurable_prod
  intro i _
  exact (show Measurable (fun r : Fin (n + 1) → ℝ => (r i) ^ (-p i)) by fun_prop).ennreal_ofReal

def radialHeatWordIntegrand {n : ℕ} (S : NormalWordSpectra)
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ)
    (u r : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  radialWordWeight p r * ∏ i, ENNReal.ofReal (modeHeatKernel S (mode i) (u i) (r i) (r (i + 1)))

private theorem measurable_duration_radial_edge {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      (q.1 i, (q.2 i, q.2 (i + 1)))) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk
    (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply (i + 1)).comp measurable_snd))

theorem radialHeatWordIntegrand_measurable {n : ℕ} (S : NormalWordSpectra)
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    Measurable (fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
      radialHeatWordIntegrand S p mode q.1 q.2) := by
  apply Measurable.mul ((measurable_radialWordWeight p).comp measurable_snd)
  exact Finset.measurable_prod _ fun i _ =>
    ((modeHeatKernel_measurable S (mode i)).comp
      (measurable_duration_radial_edge i)).ennreal_ofReal

/-- The actual positive radial heat trace, integrated in the source
order: first its radial cycle, then independent ordinary durations in
the open cube. No Green replacement is built into this definition. -/
def radialHeatWordCost {n : ℕ} (S : NormalWordSpectra) (T : ℝ)
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) : ℝ≥0∞ :=
  ∫⁻ u : Fin (n + 1) → ℝ,
    ∫⁻ r : Fin (n + 1) → ℝ, radialHeatWordIntegrand S p mode u r
      ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)
    ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict (Ioo (0 : ℝ) T))

/-- Tonelli plus the proved product-a.e. endpoint identity converts the
actual independent heat durations to the actual finite-time Green
remainder at each edge. This step is restricted to at least two edges. -/
theorem radialHeatWordCost_eq_initial {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 2) → ℝ) (mode : Fin (n + 2) → ℤ) :
    radialHeatWordCost S T p mode =
      ∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 2) => Ioo (0 : ℝ) 1),
        ENNReal.ofReal (radialInitialWord S hT p mode r) := by
  have htransfer := radialHeatData_cycle_initial (fun i => S.index (mode i))
    (fun i => S.data (mode i)) hT (radialWordWeight p)
  unfold radialHeatWordCost
  calc
    _ = ∫⁻ r : Fin (n + 2) → ℝ,
        ∫⁻ u : Fin (n + 2) → ℝ, radialHeatWordIntegrand S p mode u r
          ∂Measure.pi (fun _ : Fin (n + 2) => volume.restrict (Ioo (0 : ℝ) T))
        ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure) :=
      lintegral_lintegral_swap (radialHeatWordIntegrand_measurable S p mode).aemeasurable
    _ = ∫⁻ r : Fin (n + 2) → ℝ, radialWordWeight p r *
        (∫⁻ u : Fin (n + 2) → ℝ, ∏ i,
          ENNReal.ofReal (modeHeatKernel S (mode i) (u i) (r i) (r (i + 1)))
          ∂Measure.pi (fun _ : Fin (n + 2) => volume.restrict (Ioo (0 : ℝ) T)))
        ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure) := by
      apply lintegral_congr_ae
      filter_upwards with r
      exact lintegral_const_mul _ (Finset.measurable_prod _ fun i _ =>
        ((modeHeatKernel_measurable S (mode i)).comp
          (show Measurable (fun u : Fin (n + 2) → ℝ => (u i, (r i, r (i + 1)))) from
            (measurable_pi_apply i).prodMk measurable_const)).ennreal_ofReal)
    _ = ∫⁻ r : Fin (n + 2) → ℝ, radialWordWeight p r *
        ∏ i, ENNReal.ofReal (modeInitialKernel S hT (mode i) (r i) (r (i + 1)))
        ∂Measure.pi (fun _ : Fin (n + 2) => radialMeasure) := htransfer
    _ = _ := by
      rw [radialMeasure_pi]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem
        (MeasurableSet.univ_pi fun _ : Fin (n + 2) => measurableSet_Ioo)] with r hr
      have hp0 (i) : 0 ≤ (r i) ^ (-p i) := rpow_nonneg (hr i (mem_univ i)).1.le _
      have hK0 (i) : 0 ≤ modeInitialKernel S hT (mode i) (r i) (r (i + 1)) :=
        (modeInitialKernel_bounds S hT (mode i)
          ⟨(hr i (mem_univ i)).1, (hr i (mem_univ i)).2.le⟩
          ⟨(hr (i + 1) (mem_univ (i + 1))).1, (hr (i + 1) (mem_univ (i + 1))).2.le⟩).1
      rw [radialInitialWord, ENNReal.ofReal_prod_of_nonneg
        (fun i _ => mul_nonneg (hp0 i) (hK0 i))]
      unfold radialWordWeight
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (ENNReal.ofReal_mul (hp0 i)).symm

/-- The exact original radial finite-duration criterion in every fixed
sector with at least two intervals, with all analytic bridges now
instantiated by the actual charged and neutral heat data. -/
theorem radialHeatWordCost_finite_iff {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 2) → ℝ) (mode : Fin (n + 2) → ℤ) :
    radialHeatWordCost S T p mode ≠ ⊤ ↔ cyclicNeutralSubsetCondition p mode := by
  rw [radialHeatWordCost_eq_initial S hT p mode]
  exact radialInitialWord_finite_iff S hT p mode

theorem radialHeatWordCost_le_green {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 2) → ℝ) (mode : Fin (n + 2) → ℤ) :
    radialHeatWordCost S T p mode ≤
      ∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 2) => Ioo (0 : ℝ) 1),
        ENNReal.ofReal (radialGreenWord p mode r) := by
  rw [radialHeatWordCost_eq_initial S hT p mode]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem
    (MeasurableSet.univ_pi fun _ : Fin (n + 2) => measurableSet_Ioo)] with r hr
  exact ENNReal.ofReal_le_ofReal (radialInitialWord_upper S hT p mode hr)

def totalRadialHeatCost {n : ℕ} (S : NormalWordSpectra) (T : ℝ)
    (p : Fin (n + 1) → ℝ) (σ : Fin (n + 1) → ℤ) : ℝ≥0∞ :=
  ∑' m : ℤ, radialHeatWordCost S T p (fun i => m + σ i)

/-- The literal scalar trace order: take the radial cycle and sum its
starting angular modes at each fixed list of durations, then integrate
the independent ordinary durations. -/
def totalRadialDurationFirstCost {n : ℕ} (S : NormalWordSpectra) (T : ℝ)
    (p : Fin (n + 1) → ℝ) (σ : Fin (n + 1) → ℤ) : ℝ≥0∞ :=
  ∫⁻ u : Fin (n + 1) → ℝ, ∑' m : ℤ,
    ∫⁻ r : Fin (n + 1) → ℝ,
      radialHeatWordIntegrand S p (fun i => m + σ i) u r
      ∂Measure.pi (fun _ : Fin (n + 1) => radialMeasure)
    ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict (Ioo (0 : ℝ) T))

/-- Tonelli identifies the proved modewise cost with the original
angular-trace-first ordering. The joint actual heat integrand supplies
the required measurability; no exchange is imposed as an assumption. -/
theorem totalRadialHeatCost_eq_durationFirst {n : ℕ} (S : NormalWordSpectra) (T : ℝ)
    (p : Fin (n + 1) → ℝ) (σ : Fin (n + 1) → ℤ) :
    totalRadialHeatCost S T p σ = totalRadialDurationFirstCost S T p σ := by
  unfold totalRadialHeatCost totalRadialDurationFirstCost radialHeatWordCost
  exact (lintegral_tsum (fun m =>
    (radialHeatWordIntegrand_measurable S p (fun i => m + σ i)).lintegral_prod_right'.aemeasurable)).symm

/-- The full finite-duration normal-word criterion for N>=2, including
all starting angular modes and every exceptional zero-mode graph. The
measures are the original radial Lebesgue product and the independent
ordinary duration cube; no comparison bound is an assumption. -/
theorem normal_word_finite_duration_iff {n : ℕ} (S : NormalWordSpectra)
    {T : ℝ} (hT : 0 < T) (p : Fin (n + 2) → ℝ) (σ : Fin (n + 2) → ℤ) :
    totalRadialHeatCost S T p σ ≠ ⊤ ↔
      ((∑ i, p i) < 8 * ((n + 2 : ℕ) : ℝ) - 3) ∧
        ∀ m ∈ exceptionalAngularModes σ,
          cyclicNeutralSubsetCondition p (fun i => m + σ i) := by
  constructor
  · intro h
    have hfinite (m : ℤ) : radialHeatWordCost S T p (fun i => m + σ i) ≠ ⊤ :=
      ENNReal.ne_top_of_tsum_ne_top h m
    have hGreen (m : ℤ) : radialSectorMass p σ m ≠ ⊤ :=
      (radialSectorMass_finite_iff p σ m).mpr
        ((radialHeatWordCost_finite_iff S hT p (fun i => m + σ i)).mp (hfinite m))
    obtain ⟨m, hm⟩ := exists_allChargedSector σ
    refine ⟨(radialGreenWord_allCharged_finite_iff p (fun i => m + σ i) hm).mp (hGreen m), ?_⟩
    intro k _
    exact (radialHeatWordCost_finite_iff S hT p (fun i => k + σ i)).mp (hfinite k)
  · intro h
    have hgreen := (totalRadialGreen_finite_iff p σ).mpr h
    apply ne_top_of_le_ne_top hgreen
    exact ENNReal.tsum_le_tsum fun m => radialHeatWordCost_le_green S hT p (fun i => m + σ i)

end ActualRadialCriterion

end UV.ExpandedNormalWord

-- BEGIN HEAT-ASSEMBLY AXIOM GATE
run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the normal-word heat assembly audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial_formula,
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial_deep_lower,
    `UV.ExpandedNormalWord.subsetCost_empty,
    `UV.ExpandedNormalWord.exponent_zero,
    `UV.ExpandedNormalWord.dyadicWeight_pos,
    `UV.ExpandedNormalWord.nat_cast_drop_add,
    `UV.ExpandedNormalWord.min_cast_drop_add,
    `UV.ExpandedNormalWord.exponent_drop,
    `UV.ExpandedNormalWord.levelSet_drop,
    `UV.ExpandedNormalWord.mass_drop,
    `UV.ExpandedNormalWord.exponent_eq_sum_level_cost,
    `UV.ExpandedNormalWord.exists_uniform_negative_margin,
    `UV.ExpandedNormalWord.subsetCost_eq_sum_add_internal_edge_count,
    `UV.ExpandedNormalWord.exponent_le_negative_mass,
    `UV.ExpandedNormalWord.geometric_product_eq,
    `UV.ExpandedNormalWord.dyadicWeight_le_geometric_product,
    `UV.ExpandedNormalWord.summable_geometric_product,
    `UV.ExpandedNormalWord.summable_dyadicWeight_of_subset_cost_negative,
    `UV.ExpandedNormalWord.subsetRay_injective,
    `UV.ExpandedNormalWord.exponent_subsetRay,
    `UV.ExpandedNormalWord.dyadicWeight_subsetRay,
    `UV.ExpandedNormalWord.subset_cost_negative_of_summable_dyadicWeight,
    `UV.ExpandedNormalWord.summable_dyadicWeight_iff,
    `UV.ExpandedNormalWord.summable_dyadicWeight_iff_internal_edge_count,
    `UV.ExpandedNormalWord.not_summable_dyadicWeight_of_nonnegative_subset,
    `UV.ExpandedNormalWord.two_opposite_shifts_dyadic_iff,
    `UV.ExpandedNormalWord.four_alternating_shifts_dyadic_iff,
    `UV.ExpandedNormalWord.collarModeGreen_charged_factorization,
    `UV.ExpandedNormalWord.collarModeGreen_charged_exponential_upper,
    `UV.ExpandedNormalWord.chargedGreenDeepConstant_pos,
    `UV.ExpandedNormalWord.collarModeGreen_charged_deep_lower,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_dyadicBox,
    `UV.ExpandedNormalWord.boxIntegral_nonneg,
    `UV.ExpandedNormalWord.integral_norm_blockKernel_dyadicBox,
    `UV.ExpandedNormalWord.boxIntegral_dyadic_bounds,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_iff_summable_dyadicWeight,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_iff_internal_edge_count,
    `UV.ExpandedNormalWord.not_integrableOn_blockKernel_of_nonnegative_subset,
    `UV.ExpandedNormalWord.two_opposite_shifts_block_integral_iff,
    `UV.ExpandedNormalWord.four_alternating_shifts_block_integral_iff,
    `UV.ExpandedNormalWord.lowerBoxConstant_pos,
    `UV.ExpandedNormalWord.upperBoxConstant_pos,
    `UV.ExpandedNormalWord.baseKernel_pos,
    `UV.ExpandedNormalWord.min_scaled_upper,
    `UV.ExpandedNormalWord.blockKernel_dyadicBox_bounds,
    `UV.ExpandedNormalWord.boxVolume_mul_baseKernel,
    `UV.ExpandedNormalWord.mem_blockDomain,
    `UV.ExpandedNormalWord.mem_dyadicBox,
    `UV.ExpandedNormalWord.measurableSet_dyadicBox,
    `UV.ExpandedNormalWord.dyadicBox_subset_domain,
    `UV.ExpandedNormalWord.dyadicBox_coordinate_pos,
    `UV.ExpandedNormalWord.dyadicBoxes_cover,
    `UV.ExpandedNormalWord.dyadicBoxes_disjoint,
    `UV.ExpandedNormalWord.dyadic_width,
    `UV.ExpandedNormalWord.dyadicBox_volume_ne_top,
    `UV.ExpandedNormalWord.dyadicBox_volume_toReal,
    `UV.ExpandedNormalWord.boxVolume_pos,
    `UV.ExpandedNormalWord.rpow_dyadic_comparison,
    `UV.ExpandedNormalWord.dyadic_min,
    `UV.ExpandedNormalWord.blockKernel_pos_on_domain,
    `UV.ExpandedNormalWord.continuousOn_blockKernel_dyadicBox,
    `UV.ExpandedNormalWord.neutralUpperConstant_pos,
    `UV.ExpandedNormalWord.neutralLowerConstant_pos,
    `UV.ExpandedNormalWord.rpow_uniform_comparison,
    `UV.ExpandedNormalWord.measurable_neutralDepthKernel,
    `UV.ExpandedNormalWord.measurable_shiftedBlockKernel,
    `UV.ExpandedNormalWord.neutralDepthKernel_nonneg,
    `UV.ExpandedNormalWord.shiftedBlockKernel_nonneg,
    `UV.ExpandedNormalWord.neutralDepthKernel_upper,
    `UV.ExpandedNormalWord.neutralDepthKernel_shift_lower,
    `UV.ExpandedNormalWord.integrableOn_neutralDepthKernel_iff_shifted,
    `UV.ExpandedNormalWord.integrableOn_neutralDepthKernel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.restrict_positiveBlockDomain,
    `UV.ExpandedNormalWord.neutralDepthKernel_lintegral_ne_top_iff,
    `UV.ExpandedNormalWord.radial_change_arbitrary_power,
    `UV.ExpandedNormalWord.modeRadialGreen_exact,
    `UV.ExpandedNormalWord.modeRadialGreen_nonneg,
    `UV.ExpandedNormalWord.radialGreenWord_factorization,
    `UV.ExpandedNormalWord.depthGreenWord_nonneg,
    `UV.ExpandedNormalWord.measurable_collarDepth,
    `UV.ExpandedNormalWord.measurable_depthVertexWeight,
    `UV.ExpandedNormalWord.measurable_collarModeGreen,
    `UV.ExpandedNormalWord.measurable_collarModeGreen_coordinates,
    `UV.ExpandedNormalWord.radialPowerMeasure_map,
    `UV.ExpandedNormalWord.pi_withDensity_real,
    `UV.ExpandedNormalWord.product_radial_change,
    `UV.ExpandedNormalWord.measurable_depthGreenWord,
    `UV.ExpandedNormalWord.radialPowerMeasure_pi,
    `UV.ExpandedNormalWord.depthPowerMeasure_pi,
    `UV.ExpandedNormalWord.product_radial_change_unweighted,
    `UV.ExpandedNormalWord.radialGreenWord_lintegral_eq_depthGreenWord,
    `UV.ExpandedNormalWord.blockDomain_preimage_add_one,
    `UV.ExpandedNormalWord.integrableOn_shiftedBlockKernel_iff,
    `UV.ExpandedNormalWord.integrableOn_shiftedBlockKernel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.shifted_block_integral_iff_internal_edge_count,
    `UV.ExpandedNormalWord.neutralLeft_hasDerivAt,
    `UV.ExpandedNormalWord.neutralLeft_laplacian,
    `UV.ExpandedNormalWord.neutralRight_hasDerivAt,
    `UV.ExpandedNormalWord.neutralRight_laplacian,
    `UV.ExpandedNormalWord.neutral_wronskian,
    `UV.ExpandedNormalWord.neutralCollarGreen_fundamental_formula,
    `UV.ExpandedNormalWord.neutralCollarGreen_dirichlet_values,
    `UV.ExpandedNormalWord.neutralGreenApplied_boundary_values,
    `UV.ExpandedNormalWord.neutralGreen_solves,
    `UV.ExpandedNormalWord.neutralGreenApplied_eq_integral,
    `UV.ExpandedNormalWord.depthGreenWord_all_neutral,
    `UV.ExpandedNormalWord.radialGreenWord_all_neutral_finite_iff,
    `UV.ExpandedNormalWord.mem_unitBox,
    `UV.ExpandedNormalWord.measurableSet_unitBox,
    `UV.ExpandedNormalWord.unitBox_subset_domain,
    `UV.ExpandedNormalWord.unitBoxes_cover,
    `UV.ExpandedNormalWord.unitBoxes_disjoint,
    `UV.ExpandedNormalWord.unitBox_volume,
    `UV.ExpandedNormalWord.unitBox_volume_ne_top,
    `UV.ExpandedNormalWord.integrableOn_iff_summable_of_unitBox_bounds,
    `UV.ExpandedNormalWord.mixedLowerConstant_pos,
    `UV.ExpandedNormalWord.mixedUpperConstant_pos,
    `UV.ExpandedNormalWord.chargeVariation_nonneg,
    `UV.ExpandedNormalWord.measurable_mixedModel,
    `UV.ExpandedNormalWord.mixedModel_pos,
    `UV.ExpandedNormalWord.mixedLatticeWeight_pos,
    `UV.ExpandedNormalWord.unitBox_edge_variation,
    `UV.ExpandedNormalWord.unitBox_chargeVariation,
    `UV.ExpandedNormalWord.mixedModel_unitBox_bounds,
    `UV.ExpandedNormalWord.integrableOn_mixedModel_iff_summable,
    `UV.ExpandedNormalWord.summable_unitBlockWeight_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.summable_shifted_rpow_mul_exp,
    `UV.ExpandedNormalWord.offsetDecay_pos,
    `UV.ExpandedNormalWord.summable_offsetDecay,
    `UV.ExpandedNormalWord.summable_finite_integer_product,
    `UV.ExpandedNormalWord.summable_offsetDecay_product,
    `UV.ExpandedNormalWord.chargedAdjacent_symmetric,
    `UV.ExpandedNormalWord.chargeVariation_edge_le,
    `UV.ExpandedNormalWord.chargedAdjacent_difference_le,
    `UV.ExpandedNormalWord.chargedPath_difference_bound,
    `UV.ExpandedNormalWord.chargedComponents_offset_bound,
    `UV.ExpandedNormalWord.rpow_product_grouped,
    `UV.ExpandedNormalWord.latticeLift_injective,
    `UV.ExpandedNormalWord.latticeEncoding_injective,
    `UV.ExpandedNormalWord.latticeOffsets_cast,
    `UV.ExpandedNormalWord.mixedLatticeWeight_lift,
    `UV.ExpandedNormalWord.summable_contracted_of_summable_mixed,
    `UV.ExpandedNormalWord.shifted_coordinate_offset_bound,
    `UV.ExpandedNormalWord.shifted_rpow_offset_bound,
    `UV.ExpandedNormalWord.one_le_offsetProduct,
    `UV.ExpandedNormalWord.coordinate_le_offsetProduct,
    `UV.ExpandedNormalWord.vertexProduct_offset_bound,
    `UV.ExpandedNormalWord.neutralProduct_offset_bound,
    `UV.ExpandedNormalWord.offsetDecay_product_factorization,
    `UV.ExpandedNormalWord.mixedLatticeWeight_le_contracted_offsets,
    `UV.ExpandedNormalWord.summable_mixed_iff_contracted,
    `UV.ExpandedNormalWord.summable_mixed_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.integrableOn_mixedModel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.chargedComponent_representative,
    `UV.ExpandedNormalWord.chargedComponent_same_edge,
    `UV.ExpandedNormalWord.chargedComponent_connected,
    `UV.ExpandedNormalWord.integrableOn_mixedModel_iff_charged_components,
    `UV.ExpandedNormalWord.chargedGreenAmplitude_pos,
    `UV.ExpandedNormalWord.chargedGreen_unit_exponential_upper,
    `UV.ExpandedNormalWord.chargedGreen_exponential_lower,
    `UV.ExpandedNormalWord.chargedFrequencyBound_pos,
    `UV.ExpandedNormalWord.chargedFrequency_le_bound,
    `UV.ExpandedNormalWord.mixedGreenUpperConstant_pos,
    `UV.ExpandedNormalWord.mixedGreenLowerConstant_pos,
    `UV.ExpandedNormalWord.measurable_mixedGreenKernel,
    `UV.ExpandedNormalWord.mixedGreenKernel_nonneg,
    `UV.ExpandedNormalWord.chargedExponential_product,
    `UV.ExpandedNormalWord.mixedGreenKernel_upper,
    `UV.ExpandedNormalWord.mixedGreenKernel_shift_lower,
    `UV.ExpandedNormalWord.integrableOn_mixedGreenKernel_iff_charged_components,
    `UV.ExpandedNormalWord.mixedGreenKernel_lintegral_ne_top_iff,
    `UV.ExpandedNormalWord.cyclicBlockExponent_eq,
    `UV.ExpandedNormalWord.depthGreenWord_eq_mixedGreenKernel,
    `UV.ExpandedNormalWord.radialGreenWord_finite_iff_charged_components,
    `UV.ExpandedNormalWord.deepLatticeLift_injective,
    `UV.ExpandedNormalWord.deep_unitBox_coordinates,
    `UV.ExpandedNormalWord.deep_unitBox_depth,
    `UV.ExpandedNormalWord.deep_unitBox_charged_difference,
    `UV.ExpandedNormalWord.summable_of_integrableOn_unitBox_lower,
    `UV.ExpandedNormalWord.deepBoxWordConstant_pos,
    `UV.ExpandedNormalWord.deep_unitBox_vertex_bound,
    `UV.ExpandedNormalWord.finiteDurationDepthKernel_deepBox_lower,
    `UV.ExpandedNormalWord.finiteDurationDepthKernel_subset_cost_negative,
    `UV.ExpandedNormalWord.finiteDurationDepthKernel_integrable_iff,
    `UV.ExpandedNormalWord.charged_depth_weighted_uniform_bound,
    `UV.ExpandedNormalWord.chargedUniformRowFactor_tendsto_zero,
    `UV.ExpandedNormalWord.collarRadius_square,
    `UV.ExpandedNormalWord.modeRadialGreen_uniform_depth_bound,
    `UV.ExpandedNormalWord.modeRadialGreen_uniform_small_deep,
    `UV.ExpandedNormalWord.collarDepth_antitone_of_pos,
    `UV.ExpandedNormalWord.modeRadialGreen_uniform_small_near_tip,
    `UV.ExpandedNormalWord.angularWeight_le_one,
    `UV.ExpandedNormalWord.summable_angularWeight_square_shift,
    `UV.ExpandedNormalWord.summable_angularWeight_two_shifts,
    `UV.ExpandedNormalWord.summable_angularWeight_shift_product,
    `UV.ExpandedNormalWord.chargedModeParameter_pos,
    `UV.ExpandedNormalWord.chargedModeGreenRow_norm_le,
    `UV.ExpandedNormalWord.chargedModeGreenRow_uniform_small_deep,
    `UV.ExpandedNormalWord.chargedModeGreenRow_uniform_small_near_tip,
    `UV.ExpandedNormalWord.chargedModeGreenRow_sandwich_small_deep,
    `UV.ExpandedNormalWord.chargedDepthRemainder_radial_identity,
    `UV.ExpandedNormalWord.chargedDepthRemainder_deep_lower,
    `UV.ExpandedNormalWord.quasiMeasurePreserving_fin_pair,
    `UV.ExpandedNormalWord.cyclic_successor_ne,
    `UV.ExpandedNormalWord.ae_cyclic_duration_product,
    `UV.ExpandedNormalWord.cyclic_duration_lintegral_eq,
    `UV.ExpandedNormalWord.cyclic_routing_duration_lintegral_eq,
    `UV.ExpandedNormalWord.radialHeatData_cycle_full,
    `UV.ExpandedNormalWord.radialHeatData_cycle_initial,
    `UV.ExpandedNormalWord.radialHeatData_routing_full,
    `UV.ExpandedNormalWord.radialHeatData_routing_initial,
    `UV.ExpandedNormalWord.chargedRadialHeatData_tail_rows,
    `UV.ExpandedNormalWord.chargedDataDepthInitial_eq_remainder,
    `UV.ExpandedNormalWord.chargedDataDepthInitial_deep_lower,
    `UV.ExpandedNormalWord.fullCycle_connected,
    `UV.ExpandedNormalWord.allChargedCycle_connected,
    `UV.ExpandedNormalWord.allChargedBlock_subsingleton,
    `UV.ExpandedNormalWord.allChargedBlock_exponent,
    `UV.ExpandedNormalWord.radialGreenWord_allCharged_finite_iff,
    `UV.ExpandedNormalWord.fullCycleModel_integrable_iff,
    `UV.ExpandedNormalWord.allChargedVertexConstant_pos,
    `UV.ExpandedNormalWord.depthGreenWord_allCharged_upper,
    `UV.ExpandedNormalWord.radialGreenWord_allCharged_uniform_majorant,
    `UV.ExpandedNormalWord.allChargedRadialSum_finite,
    `UV.ExpandedNormalWord.mem_exceptionalAngularModes,
    `UV.ExpandedNormalWord.exists_allChargedSector,
    `UV.ExpandedNormalWord.radialSectorMass_finite_iff,
    `UV.ExpandedNormalWord.totalRadialGreen_finite_iff,
    `UV.ExpandedNormalWord.normalWordSpectra_nonempty,
    `UV.ExpandedNormalWord.data_kernel_eq_modeRadialGreen_closed,
    `UV.ExpandedNormalWord.data_kernel_eq_modeRadialGreen,
    `UV.ExpandedNormalWord.modeHeatKernel_measurable,
    `UV.ExpandedNormalWord.modeInitialKernel_measurable,
    `UV.ExpandedNormalWord.measurable_collarRadius,
    `UV.ExpandedNormalWord.modeDepthInitial_measurable,
    `UV.ExpandedNormalWord.collarRadius_mem_Ioc,
    `UV.ExpandedNormalWord.modeInitialKernel_bounds,
    `UV.ExpandedNormalWord.modeDepthInitial_bounds,
    `UV.ExpandedNormalWord.modeDepthInitial_neutral,
    `UV.ExpandedNormalWord.modeDepthInitial_charged,
    `UV.ExpandedNormalWord.modeDepthInitial_charged_deep_lower,
    `UV.ExpandedNormalWord.modeDepthInitial_neutral_deep_lower,
    `UV.ExpandedNormalWord.measurable_depthInitialWord,
    `UV.ExpandedNormalWord.depthInitialWord_nonneg,
    `UV.ExpandedNormalWord.depthInitialWord_upper,
    `UV.ExpandedNormalWord.depthInitialWord_eq_finiteDuration,
    `UV.ExpandedNormalWord.depthInitialWord_integrable_iff,
    `UV.ExpandedNormalWord.depthInitialWord_finite_iff,
    `UV.ExpandedNormalWord.modeInitialKernel_radial_factorization,
    `UV.ExpandedNormalWord.radialInitialWord_factorization,
    `UV.ExpandedNormalWord.radialInitialWord_lintegral_eq_depthInitialWord,
    `UV.ExpandedNormalWord.radialInitialWord_finite_iff,
    `UV.ExpandedNormalWord.radialInitialWord_upper,
    `UV.ExpandedNormalWord.radialMeasure_pi,
    `UV.ExpandedNormalWord.measurable_radialWordWeight,
    `UV.ExpandedNormalWord.radialHeatWordIntegrand_measurable,
    `UV.ExpandedNormalWord.radialHeatWordCost_eq_initial,
    `UV.ExpandedNormalWord.radialHeatWordCost_finite_iff,
    `UV.ExpandedNormalWord.radialHeatWordCost_le_green,
    `UV.ExpandedNormalWord.NormalWordSpectra.modePackage_zero,
    `UV.ExpandedNormalWord.NormalWordSpectra.modePackage_nonzero,
    `UV.ExpandedNormalWord.normal_word_finite_duration_iff,
    `UV.ExpandedNormalWord.totalRadialHeatCost_eq_durationFirst,
    `UV.ExpandedRadialOperator.radial_friedrichs_form_core,
    `UV.ExpandedRadialOperator.complexTestForm_energy,
    `UV.ExpandedRadialOperator.radialForm_represents_operator,
    `UV.ExpandedRadialOperator.radialForm_representation_converse,
    `UV.ExpandedRadialOperator.complexRadialHeat_generator,
    `UV.ExpandedRadialOperator.complexRadialHeat_complexEmbed]
  for name in roots do
    unless env.contains name do
      throwError "Missing normal-word heat assembly theorem {name}"
  Lean.logInfo m!"Normal-word heat assembly support presence: {roots.size} theorems"
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ExpandedNormalWord).isPrefixOf name ||
        name.toString.startsWith "_private.UV.ExpandedNormalWord" then
      some name else none
  let foundation : Array Lean.Name := #[
    `UV.RoughCurvature.collarRadius,
    `UV.RoughCurvature.collarRadius_in_unit_interval,
    `UV.RoughCurvature.collarDepth_in_positive_halfline,
    `UV.RoughCurvature.collarRadius_depth,
    `UV.RoughCurvature.collarDepth_radius,
    `UV.RoughCurvature.collar_radius_hasDerivAt,
    `UV.RoughCurvature.collar_weighted_radial_change,
    `UV.RoughCurvature.neutralCollarGreen,
    `UV.RoughCurvature.neutral_collar_green_exact]
  let neutralTransfer : Array Lean.Name := #[
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial,
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial_formula,
    `UV.ExpandedPositiveHeatGreen.neutralDepthInitial_deep_lower]
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
    for name in names do Lean.CollectAxioms.collect name
    for name in foundation do Lean.CollectAxioms.collect name
    for name in neutralTransfer do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless allowed.contains dependency do
      throwError "Unapproved axiom {dependency} in normal-word heat assembly"
  Lean.logInfo m!"Normal-word heat assembly namespace audited: {names.length} declarations"
  Lean.logInfo m!"Heat assembly coordinate roots: {foundation.size} declarations"
  Lean.logInfo m!"Heat assembly relocated neutral roots: {neutralTransfer.size} declarations"
  Lean.logInfo m!"Normal-word heat assembly transitive axioms: {state.axioms.toList}"
-- END HEAT-ASSEMBLY AXIOM GATE
