import UV.AngularGaussianSeries

/-! Diagonal estimate after summation over all positive charges. -/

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

def profile (P t r : ℝ) := r^(4-P)*exp (-decay t r)

def tailCost (P : ℝ) := 8*tip P*(∑' k,geom k)

theorem tailCost_pos {P : ℝ} (hp : 0≤P) : 0<tailCost P := by
  have hs : 0 < ∑' k,geom k := geom_sum.tsum_pos
    (fun k => by unfold geom; positivity) 0 (by simp [geom])
  exact mul_pos (mul_pos (by norm_num) (tip_pos hp)) hs

def major (P t r : ℝ) (k : ℕ) :=
  (8/√t)*(r^(-P)*exp (-decay t r)*mass (decay t r) k + tip P * geom k)

theorem major_bound {t r P : ℝ} (ht : 0<t) (hr : 0<r) :
    Summable (major P t r) ∧
    (∑' k,major P t r k) ≤ (256/t)*profile P t r + tailCost P/√t := by
  obtain ⟨hs,h⟩ := gaussian_bound ht hr
  have ha := hs.mul_left (r^(-P)*exp (-decay t r))
  have hb := geom_sum.mul_left (tip P)
  refine ⟨(ha.add hb).mul_left _,?_⟩
  simp only [major]
  rw [tsum_mul_left,ha.tsum_add hb,tsum_mul_left,tsum_mul_left]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h
      (show 0≤r^(-P)*exp (-decay t r) by positivity)) (le_refl _)) (by positivity)) ?_
  rw [profile,show 4-P=-P+↑(4:ℕ) by push_cast;ring,rpow_add_natCast hr.ne',tailCost]
  have hts := sqrt_pos.mpr ht
  apply le_of_eq
  field_simp
  linear_combination -256*r^(-P)*exp (-decay t r)*r^4 * sq_sqrt ht.le

def markAt (S : NormalWordSpectra) (P t r : ℝ) (k : ℕ) :=
  weight P r * ENNReal.ofReal (modeHeatKernel S ((k:ℤ)+1) t r r)

theorem mark_le_major (S : NormalWordSpectra) {t r P : ℝ}
    (ht : 0<t) (hr : r∈R) (hp : 0≤P) (k : ℕ) :
    markAt S P t r k ≤ ENNReal.ofReal (major P t r k) := by
  have hr0 := hr.1
  obtain ⟨b,hb⟩ := from_spectra S (show (k:ℤ)+1≠0 by omega)
  have hh := two_scale_diagonal b ht hr
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_pos
    (show (0:ℝ)<k+1 by positivity)] at hh
  rw [markAt,weight,hb,←ENNReal.ofReal_mul (rpow_nonneg hr0.le _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (decay_split ht hr0 k) (geom_split hr k)) (by positivity))) (rpow_nonneg hr0.le _)).trans ?_
  rw [mul_left_comm,major]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,←mul_assoc,←mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (tip_bound hr hp) (by unfold geom; positivity))

end UV.AngularWord
