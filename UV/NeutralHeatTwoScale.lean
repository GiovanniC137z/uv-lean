import UV.NeutralGaussianBounds
import UV.ExpandedNormalWordHeatAssembly

/-! Gaussian upper bound on the whole radial interval and matching
lower bound for both endpoints in the inner half. The same constants
apply to every neutral spectral package. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

variable {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i)
variable {T : ℝ} {f g w : ℝ → ℝ → ℝ}

theorem upper_closed (ht : 0<T) {x y : ℝ} (hx : x∈J) (hy : y∈J) :
    mass*(flowData b e he).heatKernel T x y ≤ P T x y := by
  have hc : Continuous (fun w => P T x w) := by
    have hg : Continuous (fun w => G T x w) := by unfold G;fun_prop
    exact hg.mul (B_cont.comp (f:=fun w => z T x w) (by unfold z;fun_prop))
  have h : closure (Ioo (0:ℝ) 1) ⊆
      {w | mass*(flowData b e he).heatKernel T x w ≤ P T x w} :=
    closure_minimal (fun _ hw => below_free b e he ht hx hw)
      (isClosed_le (continuous_const.mul (row_cont _ ht x)) hc)
  rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at h
  exact h (Ioc_subset_Icc_self hy)

theorem inner_half (ht : 0<T) (hw : T≤timeWindow)
    {x y : ℝ} (hx : x∈Ioc 0 (1/2)) (hy : y∈Ioc 0 (1/2)) (hxy : y≤x) :
    G T x y * (base/8*tag T x y) ≤ mass*(flowData b e he).heatKernel T x y := by
  have h := wall_small ht hw hx hy.1 hxy
  have hh := loss_to_wall b e he ht (window_lt hw)
    (show x∈J from ⟨hx.1,by linarith [hx.2]⟩) hy
  have hb := mul_le_mul_of_nonneg_left (B_tag ht hx.1 hy.1).1 (G_pos ht x y).le
  unfold P at hh
  linarith only [h,hh,hb]

def upper := 2/mass
def lower := (base/8)/mass

theorem upper_pos : 0<upper := div_pos (by norm_num) mass_pos
theorem lower_pos : 0<lower := div_pos (div_pos base_pos (by norm_num)) mass_pos

theorem neutral_eq (S : NormalWordSpectra) (t x y : ℝ) :
    modeHeatKernel S 0 t x y =
      (flowData S.neutral.basis S.neutral.eigenvalue S.neutral.eigenvector).heatKernel t x y := by
  change (S.modePackage 0).2.heatKernel _ _ _ = _
  rw [S.modePackage_zero 0 rfl]
  rfl

theorem neutral_gaussian_upper (S : NormalWordSpectra) {t x y : ℝ}
    (ht : 0<t) (hx : x∈J) (hy : y∈J) :
    modeHeatKernel S 0 t x y ≤ upper * G t x y * tag t x y := by
  rw [neutral_eq,upper]
  have h := (upper_closed S.neutral.basis S.neutral.eigenvalue S.neutral.eigenvector
    ht hx hy).trans (mul_le_mul_of_nonneg_left (B_tag ht hx.1 hy.1).2 (G_pos ht x y).le)
  have hm := mass_pos
  field_simp
  linarith only [h]

theorem neutral_gaussian_lower (S : NormalWordSpectra) {t x y : ℝ}
    (ht : 0<t) (hw : t≤timeWindow) (hx : x∈Ioc 0 (1/2)) (hy : y∈Ioc 0 (1/2)) :
    lower * G t x y * tag t x y ≤ modeHeatKernel S 0 t x y := by
  have h : G t x y*(base/8*tag t x y) ≤ mass*modeHeatKernel S 0 t x y := by
    rw [neutral_eq]
    rcases le_total y x with h|h
    · exact inner_half _ _ _ ht hw hx hy h
    rw [symmetry _ ht x y,show G t x y = G t y x by rw [G,G,sub_sq_comm],
      show tag t x y=tag t y x by rw [tag,tag,mul_comm x y]]
    exact inner_half _ _ _ ht hw hy hx h
  have hm := mass_pos
  unfold lower
  field_simp
  linarith only [h]

end UV.NeutralGaussian
