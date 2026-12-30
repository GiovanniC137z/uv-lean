import UV.MixedTwoPoint

/-! Sharp two-scale comparison, uniform in the duration ratio and in the spectral representation. -/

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

def root (u : ℝ) := u^((↑(8:ℕ):ℝ)⁻¹)
def price (P u v : ℝ) := model P (root u) (u+v)

theorem root_pos (hu : 0<u) : 0<root u := rpow_pos_of_pos hu _
theorem root_pow (hu : 0<u) : root u ^ 8 = u :=
  rpow_inv_natCast_pow hu.le (by decide)

theorem price_fin (hp : 0≤P) (hu : 0<u) (v : ℝ) : price P u v < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ann_finite hp _ (root_pos hu))

theorem mixed_equivalence (j : AngularCharge) (hp : 0≤p) (hq : 0≤q) :
    ∃ c D δ : ℝ,0<c ∧ 0<D ∧ 0<δ ∧ ∀ S : NormalWordSpectra, ∀ u v : ℝ, 0<u → 0<v → u+v≤δ →
      ENNReal.ofReal c*price (p+q) u v ≤ term S p q j 0 u v ∧
      term S p q j 0 u v ≤ ENNReal.ofReal D*price (p+q) u v ∧
      term S p q j 0 u v < ⊤ := by
  have hs := zero_lt_one.trans_le (scale_ge j)
  have ht := window_pos
  have hf := factor_pos (add_nonneg hp hq)
  let a := 1/8/scale j
  have ha : 0<a := by unfold a;positivity
  refine ⟨recovery j (p+q),2*factor (p+q),min (a^8) timeWindow,
    recovery_pos _ _, by positivity,by positivity,fun S u v hu hv hd => ?_⟩
  obtain ⟨b,hb⟩ := term_W S p q j u v
  rw [hb]
  have hr := root_pos hu
  have hw := hd.trans (min_le_right _ _)
  have hr1 : root u≤a := le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) ha.le
    (by rw [root_pow hu]; exact (le_add_of_nonneg_right hv.le).trans (hd.trans (min_le_left _ _)))
  have hr2 : scale j * root u ≤ 1/8 := by rw [mul_comm];exact (le_div_iff₀ hs).mp hr1
  have hh := W_upper b S hp hq hr (root_pow hu) hv
    ((le_mul_of_one_le_left hr.le (scale_ge j)).trans hr2) (window_lt hw).le
  exact ⟨W_lower b S hp hq hr (root_pow hu) hv ((le_add_of_nonneg_left hu.le).trans hw) hr2,
    hh, hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (price_fin (add_nonneg hp hq) hu v))⟩

end UV.MixedReturn
