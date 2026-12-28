import UV.ZeroBoxBudget
import UV.CTContinuumEdge
import UV.ZeroBoxLattice

/-! Restore the exact soft factors on each closed end. The low temporal mode uses the spatial norm alone. The longitudinal primitive already carries its spatial factor, and a closed trace has no endpoint phase. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open Real CTPhoton UV.SectorPlane.CTPacketGraph

def transverseRadius (q : V) :=
  √((orderedPhotonChart q).1^2+‖point q‖^2)

def lowGain (l : GradedScalarEnd) (q : V) :=
  match l with
  | .low => min 1 ‖point q‖
  | _ => 1

def soft (e : CTPhoton) (s : Bool) (q : V) (u : Bool) : ℝ :=
  if s then 1 else
    match e with
    | .transverse _ _ => min 1 (transverseRadius q)
    | .coulomb l r => lowGain (if u then r else l) q

def unscaledScalar {v : ℝ} (g : GradedGaugeCutoff v) (l : GradedScalarEnd)
    (s : Bool) (t p : ℝ) :=
  if s then l.factor g p t else
    match l with
    | .endpoint => 0
    | _ => l.factor g p t

def unscaledMark (e : CTPhoton) {v : ℝ} (g : GradedGaugeCutoff v)
    (a : ℝ) (s : Bool) (q : V) (u : Bool) :=
  let t := if u then -(orderedPhotonChart q).1 else (orderedPhotonChart q).1
  exp (-(a*‖point q‖)) * match e with
    | .transverse _ _ => 1
    | .coulomb l r => unscaledScalar g (if u then r else l) s t ‖point q‖

theorem soft_factor (e : CTPhoton) {v : ℝ} (g : GradedGaugeCutoff v)
    (a : ℝ) (s : Bool) (q : V) (u : Bool) :
    e.mark g a s q u = soft e s q u * unscaledMark e g a s q u := by
  cases e with
  | transverse i j =>
    cases u <;> cases s <;> simp [mark,soft,unscaledMark,transverseRadius,point,mul_comm]
  | coulomb i j =>
    cases u <;> cases s <;> cases i <;> cases j <;>
      simp [mark,soft,unscaledMark,unscaledScalar,lowGain,point,scalar,
        GradedScalarEnd.factor,RootedScalarEnd.factor,mul_left_comm]

theorem spatial_le (q : V) : ‖point q‖≤transverseRadius q := by
  unfold transverseRadius
  exact le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem soft_lower (e : CTPhoton) (s : Bool) (q : V) (u : Bool) :
    min 1 ‖point q‖≤soft e s q u := by
  cases s with
  | true => exact min_le_left _ _
  | false =>
    cases e with
    | transverse => exact min_le_min le_rfl (spatial_le q)
    | coulomb i j =>
      change _ ≤ lowGain (if u then j else i) q
      generalize (if u then j else i)=l
      cases l <;> first | exact min_le_left _ _ | exact le_rfl

theorem soft_cont (e : CTPhoton) (s u : Bool) : Continuous (fun q => soft e s q u) := by
  have ht : Continuous (fun p => (orderedPhotonChart p).1) := by
    simp only [ordered_photon_chart_time]
    exact (EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous
  have hp : Continuous point := spatial_continuous
  cases s with
  | true => exact continuous_const
  | false =>
    cases e with
    | transverse =>
      exact continuous_const.min
        (Real.continuous_sqrt.comp ((ht.pow 2).add (hp.norm.pow 2)))
    | coulomb i j =>
      change Continuous (fun q => lowGain (if u then j else i) q)
      generalize (if u then j else i)=l
      cases l <;> first | exact continuous_const | exact continuous_const.min hp.norm

end UV.BoxLimit