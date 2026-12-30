import UV.AngularClosedMark
import UV.ChargedDiagonalFloor

/-! Bound a marked second moment for every split, by using the
longer kernel in supremum norm and the shorter in row norm. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {J : AngularCharge} (b : ChargedBasis J)

def distSq (x y : ℝ) := ENNReal.ofReal ((y-x)^2)

theorem distSq_meas (x : ℝ) : Measurable (distSq x) := by
  unfold distSq
  fun_prop

theorem heat_dist_sq {t x : ℝ} (ht : 0<t) (hx : x∈R) :
    (∫⁻ z, distSq x z * heat (data b) t x z ∂μ) ≤ ENNReal.ofReal (2*t) := by
  have h := second_moment b ht hx
  have hi : Integrable (fun z => (data b).heatKernel t x z * (z-x)^2) μ := interval_int ((row_cont (data b) ht x).mul
    ((continuous_id.sub (continuous_const (y:=x))).pow 2))
  apply le_trans _ (ENNReal.ofReal_le_ofReal h)
  rw [ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_mono_ae
    filter_upwards [ae_interval] with z hz
    rw [mul_comm ((data b).heatKernel _ _ _),ENNReal.ofReal_mul (sq_nonneg _)]
    exact le_rfl
  filter_upwards [ae_interval] with z hz
  exact mul_nonneg ((data b).heatKernel_nonnegative ht x hx z hz) (sq_nonneg _)

theorem ordered_moment {v w x : ℝ} (hv : 0<v) (h : v≤w) (hx : x∈R) :
    (∫⁻ z, distSq x z*(heat (data b) v x z*heat (data b) w z x) ∂μ) ≤
      ENNReal.ofReal (8*√(v+w)) := by
  have hw := hv.trans_le h
  have hm : Measurable (fun z => distSq x z*heat (data b) v x z) :=
    (distSq_meas x).mul (heat_meas₂ _ _ measurable_const measurable_id)
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (4/√v)*(distSq x z*heat (data b) v x z) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_interval] with z hz
      rw [←mul_assoc,mul_comm (ENNReal.ofReal _)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ((uniform_kernel b hw hz hx).trans
        (div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr hv) (sqrt_le_sqrt h))))
    _ ≤ ENNReal.ofReal (4/√v)*ENNReal.ofReal (2*v) := by
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul' le_rfl (heat_dist_sq b hv hx)
    _ ≤ _ := by
      rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [show 4 / √v*(2*v) = 8*(v/√v) by ring,div_sqrt]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (by norm_num)

theorem split_moment {v w x : ℝ} (hv : 0<v) (hw : 0<w) (hx : x∈R) :
    (∫⁻ z, distSq x z*(heat (data b) v x z*heat (data b) w z x) ∂μ) ≤
      ENNReal.ofReal (8*√(v+w)) := by
  rcases le_total v w with h|h
  · exact ordered_moment b hv h hx
  rw [add_comm v w]
  apply le_trans _ (ordered_moment b hw h hx)
  apply lintegral_mono
  intro z
  simp only [heat,symmetry (data b) hv x z,symmetry (data b) hw z x]
  rw [mul_comm (ENNReal.ofReal ((data b).heatKernel v _ _))]

theorem path_spread {n : ℕ} {u : Fin (n+1) → ℝ} (hu : ∀ i,0<u i)
    {x : ℝ} (hx : x∈R) (i : Fin n) :
    (∫⁻ z,distSq x (z i)*path (data b) u x x z ∂cube n) ≤
      ENNReal.ofReal (8*√(∑ a,u a)) := by
  obtain ⟨v,w,hv,hw,hvw,H⟩ := interior_cut (data b) u hu i
  rw [H (distSq x) (distSq_meas x) x hx x hx,←hvw]
  exact split_moment b hv hw hx

end UV.AngularWord
