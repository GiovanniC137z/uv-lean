import UV.MovingSeamMaxObservation
import UV.MovingSeamMaxMoment

/-! Take the liminf at a time of maximum of the continuous primitive. This avoids any interchange of the limit with an uncountable supremum. -/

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
variable (h : Weight M.T) (hφ : Small φ)

def prefixMax (φ : ℝ → ℝ) (p : M.Path) :=
  height M.T (h.primitive (pathValue M φ p))

theorem prefixMax_m (hc : Continuous φ) : Measurable (prefixMax M h φ) :=
  height_m M.ht (fun p => h.continuous_primitive (path_continuous M hc p)) (primitive_at M h hc)

theorem prefixMax_nn (hc : Continuous φ) (p : M.Path) : 0 ≤ prefixMax M h φ p :=
  height_nn M.ht (h.continuous_primitive (path_continuous M hc p))

theorem clip_limit (hR : 0 ≤ R) (hc : Continuous φ) (p : M.Path)
    (hd : Tendsto (fun m => driftSize f M φ m p) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, (∀ m, k m ≤ 2^m) ∧
      Tendsto (fun m => max (min R |h.approx m (pathValue M φ p) (k m)| - debit f M h m φ p) 0)
        atTop (𝓝 (min R (prefixMax M h φ p))) := by
  have c := path_continuous M hc p
  obtain ⟨x,hx,he⟩ := height_at M.ht (h.continuous_primitive c)
  refine ⟨fun m => indexAt M.T m x, index_le M.ht hx,?_⟩
  have hp := h.approximates M.ht c hx
  have h0 : 0 ≤ min R (prefixMax M h φ p) := le_min hR (prefixMax_nn M h hc p)
  have hd' : Tendsto (fun m => debit f M h m φ p) atTop (𝓝 0) := by
    simpa only [debit,mul_zero] using hd.const_mul h.stability
  have ht := (((tendsto_const_nhds (x:=R)).min hp.abs).sub hd').max (tendsto_const_nhds (x:=0))
  unfold prefixMax at h0
  rw [Real.norm_eq_abs] at he
  rw [sub_zero,←he,max_eq_left h0] at ht
  exact ht

end UV.MovingChargedDepth.Maximal
