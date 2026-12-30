import UV.MovingSeamMaxSlab

/-! The maxima really range over arbitrary ordered subintervals. The integral against a path increment uses integration by parts, so no choice of stochastic version occurs in the supremum. -/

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
variable {b ν d : ℝ} {N : ℕ}

def onIntervals (T : ℝ) (G : ℝ → ℝ → ℂ) : Set ℝ :=
  {r | ∃ x ∈ Icc (0:ℝ) T, ∃ y ∈ Icc (0:ℝ) T, x ≤ y ∧ r = ‖G x y‖}

theorem fourier_intervals (ht : 0 < T) (b ν : ℝ) (p : RadialHistory T) :
    IsGreatest (onIntervals T (fun x y =>
      ∫ t in x..y, (exp (-b*p.val t):ℂ) * Complex.exp ((ν:ℂ)*(t:ℂ)*Complex.I)))
      (fourierMaximum T b ν p) := by
  refine ⟨interval_attained (slabModel ht) b ν p, ?_⟩
  rintro _ ⟨x,hx,y,hy,_,rfl⟩
  exact interval_bound (slabModel ht) b ν p hx hy

theorem weighted_intervals (ht : 0 < T) (w : CWeight T)
    (d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt φ (σ x) x)
    (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1)) :
    ∀ᵐ p ∂f.charged ht, IsGreatest (onIntervals T (fun x y =>
      w.h y * (φ (p.val y):ℂ) - w.h x * (φ (p.val x):ℂ) -
        ∫ t in x..y, w.d t * (φ (p.val t):ℂ))) (weightedMaximum w φ p) := by
  filter_upwards [w.attained f (slabModel ht) hc d] with p hp
  refine ⟨hp.2, ?_⟩
  rintro _ ⟨x,hx,y,hy,_,rfl⟩
  exact hp.1 x hx y hy

theorem instantaneous_values (ht : 0 < T) (b : ℝ) (p : RadialHistory T) :
    IsGreatest ((fun t => exp (-b*p.val t)) '' Icc (0:ℝ) T) (instantMaximum T b p) := by
  have c : Continuous (fun t => exp (-b*p.val t)) :=
    path_continuous (slabModel ht) (physical_c b) p
  obtain ⟨t,ht',h⟩ := height_at ht c
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at h
  refine ⟨⟨t,ht',h.symm⟩, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact (le_abs_self _).trans (height_ge c hu)

end UV.MovingChargedDepth.Maximal
