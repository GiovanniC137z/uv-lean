import UV.MovingSeamMaxChargedFourth

/-! Replace the ratio at the far endpoint by its initial value in a quadratic increment. The scaled error vanishes by Cauchy–Schwarz, the fourth moment and ratio continuity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

def swapLoss (t C : ℝ) := f.C * (√(spread f t) * √C)

theorem swap_zero (ht : 0 < T) (C : ℝ) :
    Tendsto (fun m => swapLoss f (tick T m) C) atTop (𝓝 0) := by
  simpa only [swapLoss,sqrt_zero,zero_mul,mul_zero] using
    (((spread_zero f ht).sqrt.mul_const (√C)).const_mul f.C)

theorem swap_bound {C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hφ : Small φ)
    (hn : Fourth (neutralGroundPairLaw t) φ (C*t^2)) :
    (∫ q, f.C * (|move f.f q.1 q.2| * (move φ q.1 q.2)^2) ∂neutralGroundPairLaw t) ≤
      t * swapLoss f t C := by
  letI := neutral_ground_pair_probability ht
  have h := cauchy (neutralGroundPairLaw t) (ratio_small f).move.abs (hφ.move.pow 2)
    (fun _ => abs_nonneg _) (fun _ => sq_nonneg _)
  simp only [Function.uncurry,sq_abs,←pow_mul,show (2:ℕ)*2=4 from rfl] at h
  have hk := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hn) (sqrt_nonneg (spread f t))
  rw [Real.sqrt_mul hC,Real.sqrt_sq ht.le] at hk
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.trans hk) (ratio_cap f)).trans_eq ?_
  unfold swapLoss
  ring

def localWeight (g : ℝ → ℝ) (m : Measurable g) (b : ∀ x, g x ∈ Icc (0:ℝ) 1) : Test where
  f x := f.f x ^ 2 * g x
  m := (f.m.pow_const _).mul m
  nn x := mul_nonneg (sq_nonneg _) (b x).1
  bound := ⟨f.C^2,fun x => (mul_le_of_le_one_right (sq_nonneg _) (b x).2).trans
    (pow_le_pow_left₀ (f.cap _).1 (f.cap _).2 2)⟩

theorem localWeight_le {g : ℝ → ℝ} (m : Measurable g) (b : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (x : ℝ) : (localWeight f g m b).f x ≤ f.C^2 :=
  (mul_le_of_le_one_right (sq_nonneg _) (b x).2).trans (pow_le_pow_left₀ (f.cap _).1 (f.cap _).2 2)

end UV.MovingChargedDepth.Maximal
