import UV.ZeroCarrierWave
import UV.ZeroWaveProfile
import UV.ZeroPlaneMatrix

/-! A spatial cosine times either carrier quadrature. Each directed character has squared coefficient 1/4. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

set_option maxHeartbeats 1200000

open UV.ContinueCurvatureGaussian UV.MaxwellTranslation UV.ResumeCurvatureRawIdentity

open UV.CellSpectrum
variable {D} (C : CarrierCircle D) (n : ℕ)
abbrev Beam := Bool × Bool

def opposite (i : Beam) : Beam := (i.1,!i.2)

def beams (i : Beam) :=
  momentum D (if i.2 then side C n i.1 else -side C n i.1)

def weights (s : Bool) (i : Beam) : ℂ :=
  if s then (if i.2 then -Complex.I/2 else Complex.I/2) else 1/2

theorem beams_opposite (i : Beam) : beams C n (opposite i) = -beams C n i := by
  apply Subtype.ext
  have hn (k : TorusMode) : D.mom (-k) = -D.mom k := by
    rw [show -k = 0-k by simp,D.sub,D.zero,zero_sub]
  rcases i with ⟨b,t⟩
  cases t <;> simp [beams,opposite,momentum_value,hn]

theorem weights_pair (s : Bool) (i : Beam) : weights s i * weights s (opposite i) = 1/4 := by
  rcases i with ⟨b,t⟩
  cases t <;> cases s <;> simp [weights,opposite] <;> ring_nf <;> simp <;> ring

theorem beams_injective : Function.Injective (beams C n) := by
  have hne : side C n true ≠ side C n false :=
    fun h => orientation_ne C n false (Subtype.ext h)
  rintro ⟨b,s⟩ ⟨c,t⟩ h
  have hb := side_positive C n b
  have hc := side_positive C n c
  unfold beams at h
  apply (momentum D).injective at h
  have hs : s = t := by
    have h0 := congrFun h 0
    cases s <;> cases t <;> simp at h0 ⊢ <;> omega
  subst t
  have he : side C n b = side C n c := by cases s <;> simpa using h
  cases b <;> cases c <;> simp_all

theorem beam_read (s b : Bool) (x : V) :
    ∑ t : Bool, weights s (b,t) * UV.HeatLinkMarks.phase (beams C n (b,t)) x =
      ((sqrt 2 / 2 * modeOnCover (orientation C n s b) (pull D x) : ℝ):ℂ) := by
  have h := beams_opposite C n (b,true)
  change beams C n (b,false) = -beams C n (b,true) at h
  rw [Fintype.sum_bool,h,orientation_value,←mul_assoc,
    show sqrt 2/2*sqrt 2=1 by nlinarith [sq_sqrt (show (0:ℝ)≤2 by norm_num)],one_mul]
  have he : ((beams C n (b,true) : NormalReciprocalLattice D.reciprocal) : V) =
      D.mom (side C n b) := momentum_value D _
  cases s <;> simp only [weights,Bool.false_eq_true,if_false,if_true,UV.HeatLinkMarks.phase,
    Submodule.coe_neg,he,inner_neg_right,real_inner_comm x,Complex.ofReal_neg,
    Complex.ofReal_sin,Complex.sin,Complex.ofReal_cos,Complex.cos] <;> ring

theorem probe_plane (s : Bool) :
    PlaneField (probe (separated C n s false)) (fun _ => C.u) (beams C n) (weights s) := by
  intro x z
  have he (b t : Bool) : weights s (b,t) * (⟪z,C.u.val⟫:ℂ) *
      UV.HeatLinkMarks.phase (beams C n (b,t)) x =
        (⟪z,C.u.val⟫:ℂ) * (weights s (b,t) * UV.HeatLinkMarks.phase (beams C n (b,t)) x) := by ring
  rw [Fintype.sum_prod_type]
  simp_rw [he,←Finset.mul_sum,beam_read]
  rw [Fintype.sum_bool]
  cases s <;> simp [probe,standingProfile,separated,inner_add_right,real_inner_smul_right] <;> ring

end UV.RelativeSoft.FlatPhoton