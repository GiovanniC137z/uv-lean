import UV.CriticalWilsonLogSpectrum
import UV.CriticalWilsonLogCurve
import UV.CriticalWilsonLogSize
import UV.CriticalWilsonMixedNormFamily
import UV.CriticalWilsonModel

/-! Return to the Wilson matrix in the chiral basis on the fixed physical plane. No extra hypothesis on the singular vectors or on the variation is added. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.LogDeficit

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.WilsonCharge UV.CellSpectrum UV.HeatLinkMarks
open scoped ComplexInnerProductSpace NNReal
variable {I : Type}
open UV.RelativeSoft UV.RelativeSoft.FlatPhoton UV.RelativeSpectrum UV.HeatLinkDeterminant
open UV.CriticalWilson.MixedNorm
local notation "Slot₀" => HalfIndex ⊕ HalfIndex
variable (B : Chords) (t : DepthPoint) (ξ : UV.HeatLinkMaxwell.Sample)

abbrev mark (k : ℕ) (e : ℝ) : HSKernel Slot₀ :=
  M B.D t.property.1 (B.pos t) B.s B.m ξ k e

theorem marks_skew (k : ℕ) (e : ℝ) : Skew (mark B t ξ k e) := by
  induction k generalizing e with
  | zero =>
    exact skew_entries ((chiral B.D (B.pos t) (baseField B.D t.property.1 B.s ξ)
      B.m (B.per t ξ)).skew e)
  | succ k ih =>
    exact skew_path ih (M_next B.D t.property.1 (B.pos t) B.s B.m ξ k e)

theorem physical_det (e : ℝ) : B.det t ξ e = ‖hsDet (mark B t ξ 0 e)‖ := by
  have d : (B.det t ξ e:ℂ) = hsDet (mark B t ξ 0 e) := by
    have h := congrFun (actual B.D (B.pos t) (baseField B.D t.property.1 B.s ξ)
      B.m (B.smooth t ξ) (B.per t ξ)) e
    rw [Function.comp_apply,restoredHS,
      (chiral B.D (B.pos t) (baseField B.D t.property.1 B.s ξ) B.m (B.per t ξ)).zero e,
      Complex.exp_zero,one_mul] at h
    exact h
  rw [←d,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (B.det_one t ξ e))]

theorem physical_spectrum (e : ℝ) :
    let a := mark B t ξ 0 e
    ∃ (J : Type) (d : HilbertBasis J ℂ (H Slot₀)),
      (∀ j, X a (d j) = ((‖op a (d j)‖^2:ℝ):ℂ) • d j) ∧
      HasSum (fun j => ‖op a (d j)‖^2) (‖a‖^2) ∧
      HasSum (fun j => deficit (‖op a (d j)‖^2)) (Q a) ∧
      log (B.det t ξ e) = 1/2*‖a‖^2 - 1/2*(∑' j, deficit (‖op a (d j)‖^2)) := by
  intro a
  obtain ⟨J,d,k,l,m⟩ := (marks_skew B t ξ 0 e).spectrum
  refine ⟨J,d,k,l,m,?_⟩
  rw [m.tsum_eq,Q,physical_det]
  unfold a
  ring


end UV.CriticalWilson.LogDeficit
