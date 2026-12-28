import UV.ZeroBoxDerivedTravel
import UV.ZeroBoxDerivedEstimate
import UV.CTFinishPrepared

/-! The source density before extraction of the translation delta
is a matrix element from the input column to the transferred row.
On the conserving surface this is a based derivative of the
normalized logarithm. No infinite determinant is needed. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
open Classical
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (us : List L)
  (q : L → V) (x : RootMomentum)

def radiate (r : Time) :=
  ((pencil H m u r q).route () x (CTVariation.mixed (us.map pulse))
    (momentum q us) 0).trace

def clamp (t : ℝ) : Time := ⟨fraction t,abs_le.mp (by simpa only [Real.norm_eq_abs] using fraction_bound t)⟩

theorem clamp_meas : Measurable clamp := by
  unfold clamp fraction
  fun_prop

theorem clamp_unit {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : (clamp t).val=t := by
  simp [clamp,fraction,max_eq_right ht.1,min_eq_right ht.2]

def density := ∫ t,radiate H m u us q x (clamp t) ∂segment

variable {us}

theorem radiate_eq (hn : us.Nodup) (r : Time) :
    radiate H m u us q x r=(∫ t,closed H m u us ((r,t),q) x ∂cube L) := by
  rw [radiate,←tag_mixed,routed_variation H m u r q x (uses_mixed us) hn,
    closed_average H m u r q x hn]

open UV.CommonSink in
theorem radiate_grid {d : ℝ} (hd : 0<d) (hq : ∀ i,Grid d (point (q i)))
    (hx : Grid d x.2) (hn : us.Nodup) (r : Time) :
    radiate H m u us q x r =
      (collect (fun l => bill u r.val l • (∑' j,windingTerm H m u r q x d l j))
        (.mixed us)).trace := by
  rw [radiate_eq H m u q x hn,closed_images H m u r q x hd hq hx hn]

theorem traced {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (hq : momentum q us=0) :
    (action H u q).rootDensity m (us.map pulse) 0 () x t =
      radiate H m u us q x (clamp t) := by
  rw [radiate,hq,CTAction.rootDensity,dif_pos ht]
  unfold CTShift.density pencil
  have h : clamp t=⟨t,by exact ⟨le_trans (by norm_num) ht.1,ht.2⟩⟩ := Subtype.ext (clamp_unit ht)
  rw [h]
  rfl

theorem log_jet (hm : 0<m) (hq : momentum q us=0) (S : Finset RootMomentum) (h0 : 0∈S)
    (hs : (action H u q).reach m (us.map pulse) 0 ⊆ S) :
    ctJet (us.map pulse) ((action H u q).basedLog m S () x ⟨0,h0⟩) 0 =
      density H m u us q x := by
  rw [CTAction.based_jet _ hm _ S _ hs,density,segment]
  exact setIntegral_congr_fun measurableSet_Icc fun _ ht => traced H m u q x ht hq

theorem stable_log (hm : 0<m) (hq : momentum q us=0) :
    ∀ᶠ S : Finset RootMomentum in atTop,∀ h0 : (0:RootMomentum)∈S,
      ctJet (us.map pulse) ((action H u q).basedLog m S () x ⟨0,h0⟩) 0 =
        density H m u us q x :=
  (eventually_ge_atTop _).mono fun S hs h0 => log_jet H m u q x hm hq S h0 hs

end UV.BoxLimit.Source
