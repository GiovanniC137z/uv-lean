import UV.MovingSeamMaxTests

/-! A one-step kernel identity for all nonnegative Borel tests depending on the entire past and the next observation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω]

theorem average_m {B E : Type} [MeasurableSpace B] [MeasurableSpace E]
    {K : Kernel B E} [IsSFiniteKernel K] {g : Ω → B} (hg : Measurable g)
    {H : Ω × E → ℝ≥0∞} (hh : Measurable H) :
    Measurable (fun w => ∫⁻ y, H (w,y) ∂K (g w)) :=
  hh.lintegral_kernel_prod_right' (κ := K.comap g hg)

def Predicts (G : Grid Ω) (μ : Measure Ω) (K : Kernel ℝ ℝ) (i : ℕ) :=
  ∀ F : History × ℝ → ℝ≥0∞, Measurable F →
    (∫⁻ p, F (G.seq i p,G.atTime (i+1) p) ∂μ) =
      ∫⁻ p, ∫⁻ y, F (G.seq i p,y) ∂K (G.atTime i p) ∂μ

theorem next_m (G : Grid Ω) (i : ℕ) (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    {F : History × ℝ → ℝ≥0∞} (m : Measurable F) :
    Measurable (fun p => ∫⁻ y, F (G.seq i p,y) ∂K (G.atTime i p)) :=
  average_m (K:=K) (G.at_m i) (H:=fun q => F (G.seq i q.1,q.2))
    (m.comp (((G.m i).comp measurable_fst).prodMk measurable_snd))

end UV.MovingChargedDepth.Maximal
