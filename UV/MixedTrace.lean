import UV.MixedWindow
import UV.MixedEnvelope

/-! Literal two-kernel trace. Symmetry moves the second marked point to the first. -/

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

variable (S : NormalWordSpectra) {p q a P : ℝ}

def W (p q u v : ℝ) := ∫⁻ x, ∫⁻ y,
  weight p x*weight q y * joined b S u v x y ∂μ ∂μ

def mark (P u v : ℝ) := ∫⁻ x, ∫⁻ y,
  weight P x*joined b S u v x y ∂μ ∂μ

theorem weight_pair (p q : ℝ) (hx : 0<x) :
    weight p x*weight q x = weight (p+q) x := by
  rw [weight,weight,weight,←ENNReal.ofReal_mul (by positivity),←rpow_add hx,neg_add]

theorem marking (hp : 0≤p) (hq : 0≤q) (hx : 0<x) {y : ℝ} (hy : 0<y) :
    weight p x*weight q y ≤ weight (p+q) x + weight (p+q) y := by
  rcases le_total x y with h|h
  · apply le_add_right
    rw [←weight_pair p q hx]
    exact mul_le_mul' le_rfl (weight_anti hq hx h)
  apply le_add_left
  rw [←weight_pair p q hy]
  exact mul_le_mul' (weight_anti hp hy h) le_rfl

theorem mark_swap (P : ℝ) (hu : 0<u) (hv : 0<v) :
    (∫⁻ x, ∫⁻ y, weight P y*joined b S u v x y ∂μ ∂μ) = mark b S P u v := by
  have hm : Measurable (Function.uncurry (fun x y => weight P y*joined b S u v x y)) :=
    ((weight_meas P).comp measurable_snd).mul (joined_meas b S u v measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable,mark]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  dsimp only [joined,heat]
  rw [symmetry (data b) hu x y,symmetry S.neutralData hv y x]

theorem two_marks (hp : 0≤p) (hq : 0≤q) (hu : 0<u) (hv : 0<v) :
    W b S p q u v ≤ mark b S (p+q) u v + mark b S (p+q) u v := by
  let P := p+q
  let f := fun x y => weight P x*joined b S u v x y
  have hm : Measurable (Function.uncurry f) :=
    ((weight_meas P).comp measurable_fst).mul (joined_meas b S u v measurable_fst measurable_snd)
  conv_rhs => rhs;rw [←mark_swap b S _ hu hv]
  rw [mark,←lintegral_add_left hm.lintegral_prod_right]
  apply lintegral_mono_ae
  filter_upwards [ae_interval] with x hx
  have hf : Measurable (f x) := measurable_const.mul (joined_meas b S u v measurable_const measurable_id)
  rw [←lintegral_add_left hf]
  apply lintegral_mono_ae
  filter_upwards [ae_interval] with y hy
  dsimp only [f,P]
  rw [←add_mul]
  exact mul_le_mul' (marking hp hq hx.1 hy.1) le_rfl

theorem join_integral (hu : 0<u) (hv : 0<v) (hx : x∈J) :
    (∫⁻ y,joined b S u v x y ∂μ) = ENNReal.ofReal (density b S u v x) := by
  rw [density,ofReal_integral_eq_lintegral_ofReal (pair_int b S hu hv x)
    (ae_interval.mono fun y hy => pair_pos b S hu hv hx hy)]
  apply lintegral_congr_ae
  filter_upwards [ae_interval] with y hy
  rw [pair,ENNReal.ofReal_mul ((data b).heatKernel_nonnegative hu x hx y hy)]
  rfl

end UV.MixedReturn
