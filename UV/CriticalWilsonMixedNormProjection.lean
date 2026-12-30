import UV.CriticalWilsonMixedNormTranslation

/-! The exact Fourier projection bound on the full operator with any admitted smooth deterministic shift. Its range is independent of the random sample. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)
variable (h1 : σ≤1) (u : UnitVector V) (x z : V)
open UV.RelativeSoft.Chord
variable (X : Sample) {A : V → V} {U : ℝ}
variable {K : ℝ} (n : 0 ≤ U) (k : 0 ≤ K)

open UV.CellSpectrum
local notation "Idx" => HalfIndex ⊕ HalfIndex

def point (a : ShiftBound A U) (per : LatticePeriodic D.basis A) (h1 : σ≤1) : Point D :=
  let G := baseField D hr s X
  let b := FlatPhoton.smooth D s hr X
  let F : UV.BoundedHop.Field := {
    A := field D s r X + A
    ha := b.continuous.add a.smooth.continuous
    M := G.M+U
    hm := add_nonneg G.hm a.nn
    hb := fun x => (norm_add_le ..).trans (add_le_add (G.hb x) (a.value x)) }
  ⟨σ,hs,h1,F,b.add a.smooth,fun w x => by
    simp only [F,Pi.add_apply,FlatPhoton.periodic D s r X w x,per w x],
    max 1 F.M,le_max_left ..,fun x => (F.hb x).trans (le_max_right ..)⟩

include hr r1 hs h1 in
theorem projection (U K m : ℝ) {L : ℝ} (l : 1 ≤ L) :
    ∃ S : Finset Idx, (∀ j, j∈S ↔ ‖momentum D j‖ ≤ L) ∧
      (S.card:ℝ) ≤ 16*rankPrice D*L^4 ∧
      ∀ (X : Sample) {A : V → V} (a : ShiftBound A U) (per : LatticePeriodic D.basis A)
        {e : ℝ}, |e|≤K →
        highTrace (point D hr hs s X a per h1) e m S ≤
          (m⁻¹)^2 * (L⁻¹)^2 * (capY D s r σ U K X)^2 := by
  obtain ⟨S,h,c⟩ := spectrum D l
  refine ⟨S,h,c,fun X A a per e he => ?_⟩
  exact outside (point D hr hs s X a per h1) e m S (gradient D hr r1 hs s h1 X U K he a)
    (zero_lt_one.trans_le l) (fun j hj => le_of_not_ge fun b => hj ((h j).mpr b))


end UV.CriticalWilson.MixedNorm
