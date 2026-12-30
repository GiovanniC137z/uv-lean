import UV.MovingSeamMaxReplace

/-! The accumulated variance overrun is bounded by three terms tending to zero with the mesh. These terms are independent of the particular adapted multiplier. -/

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
namespace Probe
variable (P : Probe)

def correction (σ : ℝ → ℝ) (t C : ℝ) :=
  2 * |exp (t*a.e)-1| * (∫ x, (σ x)^2 ∂f.marginalLaw) +
    exp (t*a.e)*P.loss t (f.C^2) + tiltFactor a t * swapLoss f t C

theorem correction_zero (ht : 0 < T) (σ : ℝ → ℝ) (C : ℝ) :
    Tendsto (fun m => P.correction f σ (tick T m) C) atTop (𝓝 0) := by
  have h : Tendsto (fun m => exp (tick T m * a.e)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,zero_mul,exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp ((tick_zero T).mul_const a.e)
  have h1 := (((h.sub_const 1).abs).const_mul 2).mul_const (∫ x, (σ x)^2 ∂f.marginalLaw)
  have h2 := h.mul (P.loss_zero ht (f.C^2))
  have h3 := (tiltFactor_one a T).mul (swap_zero f ht C)
  simpa only [correction,sub_self,abs_zero,mul_zero,zero_mul,add_zero] using (h1.add h2).add h3

theorem weighted_sq {g : ℝ → ℝ} (m : Measurable g) (b : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (hσ : Small σ) :
    (∫ x, g x * (σ x)^2 ∂f.marginalLaw) ∈ Icc 0 (∫ x, (σ x)^2 ∂f.marginalLaw) := by
  have h := hσ.pow 2
  exact ⟨integral_nonneg (fun x => mul_nonneg (b _).1 (sq_nonneg _)),
    integral_mono (((small_interval m b).mul h).integrable _) (h.integrable _)
      (fun x => mul_le_of_le_one_left (sq_nonneg _) (b x).2)⟩

theorem correct_scale {C J W : ℝ} (ht : 0 < t) (hJ : J ∈ Icc 0 (∫ x, (σ x)^2 ∂f.marginalLaw))
    (hW : W ≤ P.loss t (f.C^2)) :
    tiltFactor a t * (t * exp (t*energy)*(2*J+W) + t * swapLoss f t C) ≤
      2*t*J + t * P.correction f σ t C := by
  have e : tiltFactor a t * exp (t*energy) = exp (t*a.e) := by
    rw [tiltFactor,←exp_add]
    congr 1
    ring
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul (le_abs_self (exp (t*a.e)-1)) hJ.2 hJ.1 (abs_nonneg _)) ht.le
  have h2 := mul_le_mul_of_nonneg_left hW (mul_nonneg ht.le (exp_nonneg (t*a.e)))
  rw [mul_add,show tiltFactor a t * (t * exp (t*energy) * (2*J+W)) =
    t * exp (t*a.e)*(2*J+W) by rw [←e]; ring,correction]
  linarith only [h1,h2]

end Probe

end UV.MovingChargedDepth.Maximal
