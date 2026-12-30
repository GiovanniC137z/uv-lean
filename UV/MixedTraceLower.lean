import UV.MixedTraceUpper

/-! The mixed trace dominates the original two-scale model even when the charged interval shrinks far faster. -/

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

def floorFactor (P : ℝ) := (2:ℝ)^(-P)*floorConst
def recovery (j : AngularCharge) (P : ℝ) := floorFactor P / shiftCost P (scale j)

theorem floorFactor_pos (P : ℝ) : 0<floorFactor P := mul_pos (by positivity) floorConst_pos
theorem recovery_pos (j : AngularCharge) (P : ℝ) : 0<recovery j P :=
  div_pos (floorFactor_pos P) (shift_pos P (zero_lt_one.trans_le (scale_ge j)))

theorem from_window (hp : 0≤p) (hq : 0≤q) (ha : 0<a) (hu : a^8=u) (hv : 0<v)
    (hw : v≤timeWindow) (hx : x∈Ioc (scale j*a) (1/4)) :
    ENNReal.ofReal (floorFactor (p+q))*ENNReal.ofReal (1/√(u+v))*rad (p+q) (u+v) x ≤
      ∫⁻ y, weight p x*weight q y * joined b S u v x y ∂μ := by
  have hx0 := (zone ha hx).1.1
  have hu0 : 0<u := hu ▸ by positivity
  have hr := ret_pos (add_pos hu0 hv) hx0
  have he := floorConst_pos
  have hm : Measurable (joined b S u v x) :=
    joined_meas b S _ _ measurable_const measurable_id
  have h := mul_le_mul' (le_refl (weight (p+q) (2*x))) (window_return b S ha hu hv hw hx)
  rw [←lintegral_const_mul _ hm] at h
  refine le_trans ?_ (le_trans h (le_trans ?_ (setLIntegral_le_lintegral (Iic (2*x)) _)))
  · rw [rad,weight,floorFactor,mul_rpow (by norm_num : (0:ℝ)≤2) hx0.le,
      ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^(-(p+q))),
      ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^(-(p+q))),
      ENNReal.ofReal_mul (by positivity : 0≤x^(-(p+q))),
      ENNReal.ofReal_mul (by positivity : 0≤floorConst/√(u+v)),
      show floorConst/√(u+v)=floorConst*(1/√(u+v)) by ring,ENNReal.ofReal_mul he.le]
    exact le_of_eq (by ac_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae ae_interval] with y hy hy'
  rw [←weight_pair _ _ (by positivity : 0<2*x)]
  exact mul_le_mul' (mul_le_mul' (weight_anti hp hx0 (by linarith)) (weight_anti hq hy'.1 hy)) le_rfl

theorem W_lower (hp : 0≤p) (hq : 0≤q) (ha : 0<a) (hu : a^8=u) (hv : 0<v)
    (hw : v≤timeWindow) (ha1 : scale j*a≤1/8) :
    ENNReal.ofReal (recovery j (p+q))*model (p+q) a (u+v) ≤ W b S p q u v := by
  have hu0 : 0<u := hu ▸ by positivity
  have hs := zero_lt_one.trans_le (scale_ge j)
  have hpq := add_nonneg hp hq
  have h0 := move_endpoint hpq (add_pos hu0 hv) ha (scale_ge j) ha1
  have e : ENNReal.ofReal (recovery j (p+q))*ENNReal.ofReal (shiftCost (p+q) (scale j)) =
      ENNReal.ofReal (floorFactor (p+q)) := by
    rw [←ENNReal.ofReal_mul (recovery_pos _ _).le,recovery,div_mul_cancel₀ _ (shift_pos _ hs).ne']
  rw [model]
  apply le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl h0))
  rw [←mul_assoc (ENNReal.ofReal (1 / _)),mul_comm (ENNReal.ofReal (1 / _)),
    mul_assoc,←mul_assoc,e,←mul_assoc,ann,←lintegral_const_mul _ (rad_meas _ _),W,radialMeasure]
  apply le_trans _ (lintegral_mono_set (Ioc_subset_Ioc (mul_pos hs ha).le (by norm_num : (1:ℝ)/4≤1)))
  exact setLIntegral_mono' measurableSet_Ioc fun x hx => from_window b S hp hq ha hu hv hw hx

end UV.MixedReturn
