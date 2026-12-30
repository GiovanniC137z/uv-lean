import UV.MovingSeamMaxFourier
import UV.MovingSeamMaxDecay

/-! The literal interval supremum of the manuscript. The observable here is exp(−br) itself on the original path, with no modification outside the interval. -/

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

def physicalMark (b r : ℝ) := exp (-b*r)

theorem physical_c (b : ℝ) : Continuous (physicalMark b) := by unfold physicalMark; fun_prop

def intervalMax (b ν : ℝ) (p : M.Path) :=
  width M.T (transform ν (pathValue M (physicalMark b) p))

theorem interval_m (b ν : ℝ) : Measurable (intervalMax M b ν) := by
  refine width_m M.ht (fun p => transform_c ν (path_continuous M (physical_c b) p)) ?_
  intro t
  have hi : Continuous (Function.uncurry (fun (p : M.Path) r =>
      (pathValue M (physicalMark b) p r:ℂ) * UV.openingFourierWave ν r)) :=
    (Complex.continuous_ofReal.comp (joint_value M (physical_c b))).mul
      ((UV.opening_fourier_wave_continuous ν).comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hi _ _

theorem interval_nn (b ν : ℝ) (p : M.Path) : 0 ≤ intervalMax M b ν p :=
  width_nn M.ht (transform_c ν (path_continuous M (physical_c b) p))

def amplitude (b ν x y : ℝ) (p : M.Path) :=
  ∫ t in x..y, (exp (-b*p.val t):ℂ) * Complex.exp ((ν:ℂ)*(t:ℂ)*Complex.I)

theorem interval_bound (b ν : ℝ) (p : M.Path)
    (hx : x ∈ Icc (0:ℝ) M.T) (hy : y ∈ Icc (0:ℝ) M.T) :
    ‖amplitude M b ν x y p‖ ≤ intervalMax M b ν p := by
  have c := path_continuous M (physical_c b) p
  have he := width_ge (transform_c ν c) hx hy
  rw [transform_sub ν c] at he
  exact he

theorem interval_attained (b ν : ℝ) (p : M.Path) :
    ∃ x ∈ Icc (0:ℝ) M.T, ∃ y ∈ Icc (0:ℝ) M.T, x ≤ y ∧
      intervalMax M b ν p = ‖amplitude M b ν x y p‖ := by
  have c := path_continuous M (physical_c b) p
  obtain ⟨x,hx,y,hy,hxy,he⟩ := width_at M.ht (transform_c ν c)
  rw [transform_sub ν c] at he
  exact ⟨_,hx,_,hy,hxy,he⟩

end UV.MovingChargedDepth.Maximal
