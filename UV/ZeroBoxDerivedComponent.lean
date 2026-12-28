import UV.ZeroBoxDerivedMeasure
import UV.ZeroBoxThermodynamic

/-! Inputs to the limit theorem are raw marked actions. For a loop,
the only combinatorial data are the list of distinct legs, the kind
of each mark and incidence at the corner. The winding and continuum
coefficients use the very same derivative. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
  (M : GradedMatterModel ι) {k : L → Role}

inductive CornerData (k : L → Role) where
  | external (h : ∀ i,k i=.free)
  | loop (u : Kind L) (us : List L) (hn : us.Nodup) (h : Incident u us k)

def CornerData.limitValue : CornerData k → (L → V) → ℂ
  | .external _ => fun _ => 1
  | .loop u us _ _ => fun q => ∫ x,density M.rooted M.mass u us q x

def CornerData.boxValue : CornerData k → ℝ → (L → V) → ℂ
  | .external _ => fun _ _ => 1
  | .loop u us _ _ => fun d q => boxIntegral d (density M.rooted M.mass u us q)

def CornerData.envelope : CornerData k → ℝ → (L → V) → ℂ
  | .external _ => fun _ _ => 1
  | .loop u us _ _ => imageSum (law L) (closed M.rooted M.mass u us)

variable [Nonempty ι]

theorem CornerData.components (D : CornerData k) :
    Components M k (D.envelope M) (D.limitValue M) := by
  cases D with
  | external h => exact .openLine h
  | loop u us hn h =>
    have he : (fun q => ∫ x,density M.rooted M.mass u us q x)=
        total (law L) (closed M.rooted M.mass u us) :=
      funext fun q => (continuum_law M.rooted u q M.mass_pos hn).symm
    rw [limitValue,he]
    exact .cycle (law L) lapse_meas lapse_abs (expression u M.rooted M.mass us)
      (assembled M.rooted M.mass u hn h)

theorem CornerData.on_grid (D : CornerData k) {d : ℝ} (hd : 0<d) (hs : d≤1) :
    D.envelope M d=D.boxValue M d := by
  cases D with
  | external h => rfl
  | loop u us hn h => exact funext fun q => box_law M.rooted u q M.mass_pos hd hs hn

end UV.BoxLimit.Source
