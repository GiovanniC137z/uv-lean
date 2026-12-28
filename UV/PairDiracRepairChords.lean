import UV.PairDiracRepairInsertions
import UV.ContinueTwoBandFourierWilsonPath

/-! The undifferentiated kinetic and hopping symbols, the translated straight-link jet and the exact temporal difference on the composite channel. The two terms share their intermediate momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {f : K → E}

theorem zeroth (f : K → E) (u : Directions 0) (k : K) : mark f u k = f k := by
  rw [mark,iteratedFDeriv_zero_apply]

theorem chord_derivative (hf : ContDiff ℝ ∞ f) (u : Directions n)
    (v : UnitVector Spatial) (k p : K) (s : ℝ) :
    HasDerivAt (fun r : ℝ => mark f u (k+s • p+r • v.val))
      (mark f (Fin.cons v u) (k+s • p)) 0 := by
  simpa only [one_smul,zero_smul,add_zero] using mark_step hf u v (k+s • p) 1 0

theorem folded_difference (M : Model) (u : Directions n) (w : Directions m)
    (v : UnitVector Spatial) (k b p : K) (hp : p=‖p‖ • v.val) :
    let f := repairKineticRoot M.m M.τ
    mark f u (k+p)*mark f w (b+p) - mark f u k * mark f w b =
      (∫ t in (0:ℝ)..1,‖p‖ • mark f (Fin.cons v u) (k+t • p)) * mark f w (b+p) +
      mark f u k * (∫ t in (0:ℝ)..1,‖p‖ • mark f (Fin.cons v w) (b+t • p)) := by
  intro f
  have hf : ContDiff ℝ ∞ f := repair_kinetic_root_contDiff M.hm M.ht
  rw [←endpoint_difference hf u v k p hp,←endpoint_difference hf w v b p hp]
  ring

variable {X : Type} [MeasurableSpace X]

def restRoute (X : Type) [MeasurableSpace X] : Route X :=
  ⟨fun _ => 0,measurable_const⟩

theorem no_mark (M : Model) (a : ℝ) (l : Chord X 0) (x : X) (j : Site) (t : ℝ) :
    let b := restRoute X
    let p := atSite M j
    offVertex M a b l x j t = mixing p ∧
    (M.m:ℂ) • beta + onVertex M a b l l x j t = (kinetic p:ℂ) • beta := by
  intro b p
  have hs : shift l x = 0 := by simp [shift]
  have hf : transfer l x = 0 := by simp [transfer]
  have hh : phases a l x t = 1 := by simp [phases]
  constructor
  · rw [offVertex,hh,one_smul,paired,hopMark,zeroth,hs]
    simp only [b,restRoute,add_zero]
    rfl
  rw [onVertex,hh,mul_one,one_smul]
  simp only [squareSpin,rootAt,lmark,zeroth,b,restRoute,stepRoute,hf,hs,add_zero]
  rw [←add_smul,←Complex.ofReal_add,←sq,repair_kinetic_square M.hm M.ht.le]
  rfl

theorem exact_split (M : Model) (a : ℝ) (l : Chord X 0) (x : X) (j : Site) (t : ℝ) :
    (M.m:ℂ) • beta + onVertex M a (restRoute X) l l x j t +
      offVertex M a (restRoute X) l x j t = generator (atSite M j) := by
  rw [(no_mark M a l x j t).2,(no_mark M a l x j t).1,←generator_split]

end UV.FixedShell
