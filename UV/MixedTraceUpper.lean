import UV.MixedTrace

/-! Upper bound for the literal trace with constants independent of the ratio u/v. -/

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

def model (P a t : ℝ) := ENNReal.ofReal (1/√t)*ann P t a

def factor (P : ℝ) := C * annCost P

theorem factor_pos (hp : 0≤P) : 0<factor P :=
  mul_pos C_pos (annCost_pos hp)

theorem mark_estimate (hp : 0≤P) (ha : 0<a) (hu : a^8=u) (hv : 0<v)
    (ha1 : a≤1/8) (ht : u+v≤1) :
    mark b S P u v ≤ ENNReal.ofReal (factor P)*model P a (u+v) := by
  have hu0 : 0<u := hu ▸ by positivity
  have ht0 := add_pos hu0 hv
  have hc := C_pos
  have hh := annCost_pos hp
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (C/√(u+v)) * major P u (u+v) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_interval] with x hx
      have hm : Measurable (joined b S u v x) :=
        joined_meas b S u v measurable_const measurable_id
      rw [lintegral_const_mul _ hm,join_integral b S hu0 hv hx]
      refine le_trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (integrated_return b S hu0 hv ht hx))) ?_
      have hx0 := hx.1
      have hr := ret_pos ht0 hx0
      rw [major,rad,weight,ENNReal.ofReal_mul (by positivity : 0≤x^(-P)),
        ENNReal.ofReal_mul (by positivity : 0≤C/√(u+v)*ret (u+v) x),
        ENNReal.ofReal_mul (by positivity : 0≤C/√(u+v))]
      exact le_of_eq (by ac_rfl)
    _ ≤ ENNReal.ofReal (C/√(u+v)) * (ENNReal.ofReal (annCost P) * ann P (u+v) a) := by
      rw [lintegral_const_mul _ (major_meas _ _ _)]
      exact mul_le_mul' le_rfl (by simpa only [hu] using all_cost hp ht0 ha ha1 ht)
    _ = _ := by
      rw [model,factor,show C/√(u+v) = C*(1/√(u+v)) by ring,
        ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul hc.le]
      ac_rfl

theorem W_upper (hp : 0≤p) (hq : 0≤q) (ha : 0<a) (hu : a^8=u) (hv : 0<v)
    (ha1 : a≤1/8) (ht : u+v≤1) :
    W b S p q u v ≤ ENNReal.ofReal (2*factor (p+q))*model (p+q) a (u+v) := by
  have hf := factor_pos (add_nonneg hp hq)
  have hm := mark_estimate b S (add_nonneg hp hq) ha hu hv ha1 ht
  rw [two_mul,ENNReal.ofReal_add hf.le hf.le,add_mul]
  exact (two_marks b S hp hq (hu ▸ by positivity) hv).trans (add_le_add hm hm)

end UV.MixedReturn
