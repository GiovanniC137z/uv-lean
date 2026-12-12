import UV.ChordMass

noncomputable section
namespace UV.RelativeSoft
open Filter MeasureTheory Set Real Matrix UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator


namespace Chiral

variable {d σ : ℝ} (hd : 0<d) (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A)
include hd hs hA

theorem adjoint (hp : LatticePeriodic (boxBasis hd) A)
    (l k : TorusMode) (i j : Fin 4) :
    conj (relativeFourierBlock hd hs e hA k l j i) = -relativeFourierBlock hd hs e hA l k i j := by
  let b := boxBasis hd
  let μ := cellVolume b
  let P := normalizedWave b (boxMomentum d l)
  let Q := normalizedWave b (boxMomentum d k)
  let K := fun x y => relativeChordEndpoint b σ e A x y (i,j)
  obtain ⟨B,hB,H⟩ := endpoint_entry_bound b hs.1
  have hi : Integrable (Function.uncurry (fun x y => conj (P x)*(K x y*Q y))) (μ.prod μ) := by
    have hp' : Measurable (fun p : OSFourSpace × OSFourSpace => conj (P p.1)) := by
      unfold P normalizedWave phase; fun_prop
    have hq : Measurable (fun p : OSFourSpace × OSFourSpace => Q p.2) := by
      unfold Q normalizedWave phase; fun_prop
    have hk : Measurable (fun p : OSFourSpace × OSFourSpace => K p.1 p.2) :=
      (relativeSquareKernel b hs e hA i j).measurable
    let r : ℝ := |(√(cellSize b))⁻¹|
    refine Integrable.mono' (integrable_const (r*((B+B)*r)))
      (hp'.mul (hk.mul hq)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have ub : ‖K p.1 p.2‖ ≤ B+B :=
      (norm_sub_le _ _).trans (add_le_add (H e A _ _ _ _) (H 0 A _ _ _ _))
    change ‖conj (P p.1)*(K p.1 p.2*Q p.2)‖ ≤ _
    simp only [norm_mul,RCLike.norm_conj,P,Q,normalizedWave,
      phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,r]
    gcongr
  rw [relative_chord_fourier_entry,relative_chord_fourier_entry]
  simp only [←integral_const_mul, ←integral_conj]
  rw [integral_integral_swap hi,←integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [←integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  simp only [P,Q,K,b,map_mul,starRingEnd_self_apply,relativeChordEndpoint, PiLp.sub_apply,
    map_sub,endpoint_skew hp hs.1]
  ring

end Chiral
end UV.RelativeSoft
