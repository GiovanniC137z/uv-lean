import UV.NeutralParabolic
import UV.NeutralEuler

/-! Both boundary comparisons are instances of a signed linear combination
of the free solution and the stationary regular solution x². -/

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

theorem strip_linear {δ y : ℝ} (hd : 0<δ) (hy : 0<y) (a C : ℝ)
    (hB : ∀ t∈Ioc 0 (δ+T),0≤a*P t 1 y+C) :
    Strip T (fun s x => a*P (δ+s) x y+C*x^2)
      (fun s x => a*Px (δ+s) x y+C*(2*x)) (fun s x => a*Pt (δ+s) x y) where
  cont s _ := (continuous_const.mul (P_cont _ _)).add (by fun_prop)
  zero s _ := by simp [P,z]
  one s hs := by simpa using hB (δ+s) ⟨add_pos_of_pos_of_nonneg hd hs.1,
    by linarith [hs.2]⟩
  time s hs x _ := by
    have ht := add_pos_of_pos_of_nonneg hd hs.1
    have h := (P_time ht x y).comp s ((hasDerivAt_id' s).const_add δ)
    rw [mul_one] at h
    exact (h.const_mul a).add_const _
  ctime q hq := by
    have ht := add_pos_of_pos_of_nonneg hd hq.1.1
    have hc : ContinuousAt (fun u : ℝ × ℝ => (δ+u.1,u.2)) q := by fun_prop
    have H := (Pt_cont (x:=q.2) ht y).comp (f:=fun u : ℝ × ℝ => (δ+u.1,u.2)) hc
    exact (continuousAt_const.mul H).continuousWithinAt
  space s hs x hx := by
    have ht := add_pos_of_pos_of_nonneg hd hs.1
    have h' : HasDerivAt (fun r : ℝ => C*r^2) (C*(2*x)) x := by
      simpa using ((hasDerivAt_id' x).pow 2).const_mul C
    refine ⟨((P_space ht hx.1 hy).const_mul a).add h',?_⟩
    convert ((P_equation ht hx.1 hy).const_mul a).add
      (((hasDerivAt_id' x).const_mul 2).const_mul C) using 1
    have h0 := hx.1
    unfold V
    field_simp
    ring

theorem compare_linear (ht : 0<T) {δ y : ℝ} (hd : 0<δ) (hy : 0<y) (a C : ℝ)
    (hC : 0≤C) (hB : ∀ t∈Ioc 0 (δ+T),0≤a*P t 1 y+C)
    {r : ℝ} (hr : r∈J) :
    a*(∫ x,(flowData b e he).heatKernel T r x*P δ x y ∂μ) ≤ a*P (δ+T) r y+C*r^2 := by
  have h₀ : ∀ x∈I, a*P δ x y ≤ a*P (δ+0) x y+C*x^2 := fun x _ => by
    rw [add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _))
  rw [←integral_const_mul]
  simp_rw [mul_left_comm a ((flowData b e he).heatKernel _ _ _)]
  exact compare_strip b e he (strip_linear hd hy a C hB) ht
    (continuous_const.mul (P_cont _ _)) h₀ hr

end UV.NeutralGaussian
