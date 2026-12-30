import UV.AngularSliceCount
import UV.AngularShell

/-! Extract the actual solid angle factor and integrate on the annulus. -/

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

def bottomCost (P : ℝ) := (2:ℝ)^(-P)/16384

theorem bottomCost_pos (P : ℝ) : 0<bottomCost P := by
  unfold bottomCost
  positivity

theorem count_volume (P : ℝ) {x t : ℝ} (ht : 0<t) (hx : 0<x) :
    bottomCost P * t⁻¹ * x^(4-P) = width x t / 2 * floorAt P t x := by
  rw [width,floorAt,bottomCost,show 4-P=↑(4:ℕ)+(-P) by push_cast;ring,
    rpow_add hx,rpow_natCast,mul_rpow (by norm_num : (0:ℝ)≤2) hx.le]
  have hs := sqrt_pos.mpr ht
  field_simp
  rw [sq_sqrt ht.le]
  ring

theorem bottom_integral {n m : ℕ} (S : NormalWordSpectra) {p u : Fin (n+1) → ℝ}
    {s : Fin (n+1) → ℤ} (hm : ∀ i, |s i| ≤ m) (hp : ∀ i,0≤p i) (hu : ∀ i,0<u i)
    {a : ℝ} (ha : a∈R) (he : ∑ i,u i = a^8) :
    ENNReal.ofReal (bottomCost (∑ i,p i)*(a^8)⁻¹) *
      shell (∑ i,p i) (stretch n m*a) (1/2) ≤ allCharged S p s u := by
  let P := ∑ i,p i
  have h0 := bottomCost_pos P
  have ht := pow_pos ha.1 8
  have hl := mul_pos (zero_lt_one.trans_le (stretch_ge n m)) ha.1
  have hm0 : Measurable (fun r : ℝ => ENNReal.ofReal (r^(4-P))) := by fun_prop
  rw [by_radius,radialMeasure,shell,←lintegral_const_mul _ hm0]
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc hl.le (show (1:ℝ)/2≤1 by norm_num)))
  apply setLIntegral_mono' measurableSet_Ioc
  intro x hx
  have hx0 := hl.trans hx.1
  rw [←ENNReal.ofReal_mul (mul_nonneg h0.le (inv_nonneg.mpr ht.le)),count_volume _ ht hx0,
    ENNReal.ofReal_mul (show 0≤width x (a^8)/2 by unfold width;positivity)]
  exact many_slices S hm hp hu ha he hx

end UV.AngularWord
