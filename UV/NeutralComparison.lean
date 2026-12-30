import UV.NeutralGaussianLimit
import UV.NeutralPencilStrip
import UV.NeutralOuter
import UV.ChargedRadialMoments

/-! The actual normalized Friedrichs kernel lies below the regular free
solution. A stationary barrier controls the loss to the outer boundary. -/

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

theorem P_nonneg (ht : 0<T) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    0 ≤ P T x y := by
  exact mul_nonneg (G_pos ht x y).le ((mul_nonneg base_pos.le
    (le_min zero_le_one (sq_nonneg _))).trans (B_bounds (z_pos ht hx hy)).1)

theorem P_right {x y : ℝ} (ht : 0<T) :
    Tendsto (fun δ => P (δ+T) x y) (𝓝[>] 0) (𝓝 (P T x y)) := by
  have h := (P_time ht x y).continuousAt.tendsto
  have h₁ : Tendsto (fun δ : ℝ => δ+T) (𝓝[>] 0) (𝓝 T) := by
    simpa using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).add_const T
  exact h.comp h₁

theorem outer_right {y : ℝ} (ht : 0<T) :
    Tendsto (fun δ => outer (δ+T) y) (𝓝[>] 0) (𝓝 (outer T y)) := by
  have hc : ContinuousAt (fun δ => outer (δ+T) y) 0 := by
    unfold outer
    fun_prop (disch:=simp; positivity)
  simpa using hc.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

theorem kernel_test_limit (ht : 0<T) (x : ℝ) {y : ℝ} (hy : y∈Ioo 0 1) :
    Tendsto (fun δ => ∫ v,(flowData b e he).heatKernel T x v*P δ v y ∂μ)
      (𝓝[>] 0) (𝓝 (mass*(flowData b e he).heatKernel T x y)) := by
  obtain ⟨M,hM,H⟩ := (flowData b e he).heatKernel_uniform ht
  exact approximate (row_cont _ ht x) hM (H x) hy

theorem below_free (ht : 0<T) {x y : ℝ} (hx : x∈J) (hy : y∈Ioo 0 1) :
    mass*(flowData b e he).heatKernel T x y ≤ P T x y := by
  apply le_of_tendsto_of_tendsto (kernel_test_limit b e he ht x hy) (P_right ht)
  filter_upwards [self_mem_nhdsWithin] with δ hd
  have hb : ∀ t∈Ioc 0 (δ+T),0≤1*P t 1 y+0 :=
    fun t h => by simpa using P_nonneg h.1 zero_lt_one hy.1
  simpa using compare_linear b e he ht (show 0<δ from hd) hy.1 1 0 le_rfl hb hx

theorem loss_to_wall (ht : 0<T) (ht1 : T<1)
    {x y : ℝ} (hx : x∈J) (hy : y∈Ioc 0 (1/2)) :
    P T x y ≤ mass*(flowData b e he).heatKernel T x y + outer T y*x^2 := by
  have hy0 : y∈Ioo (0:ℝ) 1 := ⟨hy.1,by linarith [hy.2]⟩
  apply le_of_tendsto_of_tendsto (P_right ht)
    ((kernel_test_limit b e he ht x hy0).add ((outer_right ht).mul_const (x^2)))
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr ht1)] with δ hd
  have hb : ∀ t∈Ioc 0 (δ+T),0≤ -1*P t 1 y+outer (δ+T) y := by
    intro t h
    linarith [boundary h (by linarith [hd.2]) hy]
  have HH := compare_linear b e he ht hd.1 hy.1 (-1) (outer (δ+T) y)
    (outer_pos hy.1 _).le hb hx
  linarith

end UV.NeutralGaussian
