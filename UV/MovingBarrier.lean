import UV.ConformalRadialComparison

/-! Uniform pointwise estimates for a positive ground mode in a moving collar. The lower barrier works all the way to the location of a maximum. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable (hf : Continuous F) (fp : ∀ y : ℝ,0<y→0<F y)
  (hq : 0<q) (hE : 0≤E)
  (hc : Continuous ψ) (hz : ψ 0=0) (hp : ∀ y∈Ioo (0:ℝ) 1,0<ψ y)
  (dψ : ∀ y∈Ioo (0:ℝ) 1,HasDerivAt ψ ((F y)⁻¹*η y) y)
  (dη : ∀ y∈Ioo (0:ℝ) 1,HasDerivAt η ((q^2*(F y)⁻¹-E*F y)*ψ y) y)
include fp hc hz hp dψ dη

include hf hq hE in
theorem lower_barrier (tip : Tendsto (leftSolution F q) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hx : x∈Ioo (0:ℝ) 1) (hr : r∈Ioc (0:ℝ) x) :
    ψ x * exp (-q*profileClock F r) ≤ ψ r := by
  let Y := leftSolution F q
  have wtip : Tendsto ψ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [hz] using (hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi (0:ℝ))))
  have inc {y} (hy : y∈Ioo (0:ℝ) x) : y∈Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans hx.2⟩
  have hy : Y x≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (profileClock_nonneg F fp ⟨hx.1,hx.2.le⟩))
  have ht := tip_comparison (R:=x) (p:=fun y => (F y)⁻¹) (u:=fun y => ψ y-ψ x*Y y)
    (v:=fun y => η y-ψ x*leftFlux F q y) (fun y h => inv_pos.mpr (fp y h.1))
    (hc.continuousOn.sub (continuousOn_const.mul fun y h =>
      (leftSolution_hasDerivAt F hf fp q h.1).continuousAt.continuousWithinAt))
    (by simpa using wtip.sub (tip.const_mul (ψ x)))
    (sub_nonneg.mpr (mul_le_of_le_one_right (hp x hx).le hy))
    (fun y h => by
      convert (dψ _ (inc h)).sub ((leftSolution_hasDerivAt F hf fp q h.1).const_mul (ψ x)) using 1
      dsimp only [Y]; ring)
    (fun y h hn => by
      refine ⟨_,?_,(dη _ (inc h)).sub ((leftFlux_hasDerivAt F hf fp q h.1).const_mul (ψ x))⟩
      have H := mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hq) (inv_pos.mpr (fp y h.1))) hn
      have H' := mul_nonneg (mul_nonneg hE (fp y h.1).le) (hp y (inc h)).le
      dsimp only [Y] at H
      linarith only [H,H'])
  exact sub_nonneg.mp (ht r hr)

theorem tip_max (hx : x∈Ioo (0:ℝ) 1) (hl : ∀ y∈Ioo (0:ℝ) x,E*(F y)^2<q^2)
    (hr : r∈Icc (0:ℝ) x) : ψ r ≤ ψ x := by
  have inc {y} (hy : y∈Ioo (0:ℝ) x) : y∈Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans hx.2⟩
  have ht := flux_interval hx.1 (fun y => (F y)⁻¹) (fun y => ψ x-ψ y) (fun y => -η y)
    (fun y h => inv_pos.mpr (fp y h.1)) (continuousOn_const.sub hc.continuousOn)
    (by simpa only [hz,sub_zero] using (hp x hx).le) (by simp)
    (fun y h => by convert (dψ _ (inc h)).const_sub (ψ x) using 1;ring)
    (fun y h _ => by
      refine ⟨_,?_,(dη _ (inc h)).neg⟩
      apply neg_neg_of_pos
      refine mul_pos ?_ (hp _ (inc h))
      rw [←div_eq_mul_inv,sub_pos,lt_div_iff₀ (fp _ h.1)]
      linarith only [hl _ h])
  exact sub_nonneg.mp (ht r hr)

end UV.MovingCollar
