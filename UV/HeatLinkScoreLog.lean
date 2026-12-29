import UV.HeatLinkScoreJets

/-! The directional log derivative and Hessian use one positive ordinary determinant. The first derivative has a deterministic bound at fixed volume. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.BoundedHop UV.HeatBulk.Variation
variable {a m R : ℝ} {b : Frame} (F B : Connection b) (e : ℝ) (ha : 0 < a)

def speed (m : ℝ) := deriv (potential F B e ha m) 0

theorem weight_positive (t : ℝ) : 1 ≤ weight F B e ha m t :=
  (weight_interval ha e m _).1

theorem speed_formula :
    speed F B e ha m = iteratedDeriv 1 (weight F B e ha m) 0 / weight F B e ha m 0 := by
  have g : ContDiff ℝ ∞ (weight F B e ha m) := smooth_weight F B e ha
  rw [iteratedDeriv_one]
  exact ((g.differentiable (by decide) _).hasDerivAt.log
    (zero_lt_one.trans_le (weight_positive ..)).ne').deriv

theorem hessian_formula :
    second F B e ha m = iteratedDeriv 2 (weight F B e ha m) 0 / weight F B e ha m 0 -
      speed F B e ha m ^ 2 := by
  let f := weight F B e ha m
  have g : ContDiff ℝ ∞ f := smooth_weight F B e ha
  have d (x) := (g.differentiable (by decide) x).hasDerivAt
  have p (x) : f x ≠ 0 := (zero_lt_one.trans_le (weight_positive ..)).ne'
  have j : deriv (potential F B e ha m) = deriv f / f :=
    funext fun x => ((d x).log (p x)).deriv
  rw [second,speed,j,((Volume.d₂ g 0).hasDerivAt.div (d 0) (p 0)).deriv,
    show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
  change _ = deriv (deriv f) 0 / f 0 - (deriv f 0 / f 0)^2
  have := p 0
  field_simp
  ring

theorem speed_bound {M : ℝ} (hm : 0 ≤ M) (h : ∀ x, ‖B.A x‖ ≤ M) :
    ‖speed F B e ha m‖ ≤ cap b ha m e M 1 := by
  have p : 1 ≤ weight F B e ha m 0 := weight_positive ..
  rw [speed_formula,norm_div,Real.norm_of_nonneg (zero_le_one.trans p)]
  exact (div_le_self (norm_nonneg _) p).trans (uniform_jet F B e ha hm h 1 0)


end UV.HeatBulk.Score
