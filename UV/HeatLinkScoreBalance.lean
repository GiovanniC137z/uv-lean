import UV.HeatLinkScoreUpper
import UV.HeatLinkScoreParts

/-! The sharp comparison uses the covariance and the mean change of the logarithm under one and the same photon probability. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
variable {n : ℕ} {V : Cube n → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Cube n} {W : Ω → ℝ → ℝ} (m : MeasurePreserving X μ (normal n))
  (hv : BoundedLog V) (u : Cube n) (r : ∀ x t, W x t = exp (V (X x + t • u)))

open UV.PhotonLimit Source

def changeLog (W : Ω → ℝ → ℝ) (t : ℝ) (x : Ω) :=
  Real.log (W x t) + Real.log (W x (-t)) - 2 * Real.log (W x 0)

structure Balance (μ : Measure Ω) (W : Ω → ℝ → ℝ) (L : Ω → ℝ) (q δ : ℝ) : Prop
    extends Parts μ W L q where
  residual : δ < 1 → ∀ P : Weight μ, (∀ x, P.f x = W x 0) → ∀ A : ℝ,
    Tendsto (fun t => (∫ x, changeLog W t x ∂P.lawMeasure)/t^2) (𝓝[≠] (0:ℝ)) (𝓝 A) →
      variance μ P.f L - q - A ≤ sharp δ * q

variable [IsFiniteMeasure μ] (g : Regular μ W) (j : Integrable (fun x => probe u (X x)) μ)
include m hv r g j

theorem balance {δ : ℝ} (d : 0 ≤ δ) (h : Curvature V δ) :
    Balance μ W (fun x => probe u (X x)) (quad u) δ := by
  refine ⟨by_parts m hv u r g j,?_⟩
  intro s P p A f
  have y (x) : P.f x = exp (V (X x)) := by rw [p,r,zero_smul,add_zero]
  have q (t) : changeLog W t = fun x => diff V (X x) (t • u) := by
    ext x
    simp only [changeLog,r,Real.log_exp,neg_smul,zero_smul,add_zero,diff,sub_eq_add_neg]
  simp_rw [q,mean_mark m hv u P y] at f
  rw [funext y,projected_variance m hv u]
  exact excess h hv u d s f


end UV.HeatBulk.Score
