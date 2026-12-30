import UV.MixedNearReturn
import UV.MixedAnnulus

/-! Matching one-endpoint lower bound with the other endpoint at most twice as large. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.MixedReturn

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

open UV.ChargedBridge UV.NeutralGaussian
variable {j : AngularCharge} (b : ChargedBasis j) {u v x : ℝ}

open UV.AngularWord
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable (S : NormalWordSpectra)
def joined (u v x y : ℝ) :=
  heat (data b) u x y * heat S.neutralData v y x

def floorConst := min (nearConst/2) (1/64)

theorem floorConst_pos : 0<floorConst := by
  have := nearConst_pos
  unfold floorConst
  positivity

theorem joined_meas {X : Type*} [MeasurableSpace X] (u v : ℝ)
    {a c : X → ℝ} (ha : Measurable a) (hc : Measurable c) :
    Measurable (fun s => joined b S u v (a s) (c s)) :=
  (heat_meas₂ _ _ ha hc).mul (heat_meas₂ _ _ hc ha)

theorem short_return (hu : 0<u) (hv : 0<v) (h : u≤v) (hw : v≤timeWindow)
    (hx : x∈Ioc 0 (1/4)) (hc : 64*u≤x^2) (hl : u*loss j x ≤ 1/4) :
    ENNReal.ofReal (floorConst/√(u+v)*ret (u+v) x) ≤
      ∫⁻ y in Iic (2*x),joined b S u v x y ∂μ := by
  have hp := nearConst_pos
  have hr := ret_pos (add_pos hu hv) hx.1
  have hh : ENNReal.ofReal (floorConst/√(u+v)*ret (u+v) x) ≤
      ENNReal.ofReal (nearConst/√(u+v)*ret (u+v) x)*ENNReal.ofReal (1/2) := by
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (min_le_left _ _) (sqrt_nonneg _)) hr.le)
    exact le_of_eq (by ring)
  apply hh.trans
  apply le_trans (mul_le_mul' le_rfl (short_charged b hu ⟨hx.1,by linarith [hx.2]⟩ hl))
  apply le_trans _ (lintegral_mono_set (f:=joined b S u v x)
    (show band x (16*u) ⊆ Iic (2*x) from fun _ hy => (from_band hx.1 hc hy).2))
  rw [←lintegral_const_mul _ (heat_meas₂ _ _ measurable_const measurable_id')]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (band_meas x (16*u))] with y hy
  dsimp only [joined]
  rw [mul_comm]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (near_point S hu hv h hw hx hc hy))

theorem far_return (hu : 0<u) (hv : 0<v)
    (hx : x∈Ioc 0 (1/4)) (hc : 512*(u+v)≤x^2) (hl : (u+v)*loss j x ≤ 1/4) :
    ENNReal.ofReal (floorConst/√(u+v)*ret (u+v) x) ≤
      ∫⁻ y in Iic (2*x),joined b S u v x y ∂μ := by
  have hp := floorConst_pos
  have hh : floorConst/√(u+v)*ret (u+v) x ≤ 1/(64*√(u+v)) := by
    apply (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
    rw [show 1/(64*√(u+v))=(1/64)/√(u+v) by ring]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  apply (ENNReal.ofReal_le_ofReal hh).trans
  apply le_trans (long_charged b hu hv ⟨hx.1,by linarith [hx.2]⟩ hl hc)
  have hs : band x (x^2) ⊆ Iic (2*x) := by
    intro y hy
    change (y-x)^2≤x^2 at hy
    rw [sq_le_sq,abs_of_pos hx.1,abs_le] at hy
    exact show y≤2*x by linarith [hy.2]
  apply le_trans _ (lintegral_mono_set (f:=joined b S u v x) hs)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae ae_interval] with y hy
  have he := neutral_dominates S.neutral.basis S.neutral.eigenvalue
    S.neutral.eigenvector b hv y hy x ⟨hx.1,by linarith [hx.2]⟩
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal he)

theorem window_return {a : ℝ} (ha : 0<a) (hu : a^8=u) (hv : 0<v) (hw : v≤timeWindow)
    (hx : x∈Ioc (scale j*a) (1/4)) :
    ENNReal.ofReal (floorConst/√(u+v)*ret (u+v) x) ≤
      ∫⁻ y in Iic (2*x),joined b S u v x y ∂μ := by
  obtain ⟨hz,hc,hl⟩ := zone ha hx
  rw [hu] at hc hl
  have hu0 : 0<u := hu ▸ by positivity
  have hp : 0≤loss j x := by unfold loss; positivity
  rcases le_total u v with h|h
  · exact short_return b S hu0 hv h hw hz (by linarith)
      ((mul_le_mul_of_nonneg_right (by linarith) hp).trans hl)
  exact far_return b S hu0 hv hz (by linarith)
    ((mul_le_mul_of_nonneg_right (by linarith) hp).trans hl)

end UV.MixedReturn
