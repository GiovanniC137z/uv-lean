import UV.LocalNormalSpectrumUniform
import UV.LocalNormalOrders

/-! Build the connected moment table from the common field itself. Every component subproduct is integrable, including those for disconnected matter graphs. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}

variable {H : Packet h} {m : 0 < M} {b : HilbertBasis I ℝ Ambient}
namespace Process
variable (A : Process H m b)

variable [Fintype J] {L : Type}

def regular (g : Sample J → ℂ) : Prop := Tame (fun _ : Unit => g)

theorem regular_mul {f : Sample J → ℂ} (k : regular f) (c : ℂ) :
    regular (fun x => c * f x) :=
  (tame_const (fun _ : Unit => c) (norm_nonneg _) (fun _ => le_rfl)).mul k

theorem regular_prod (s : Finset L) {g : L → Sample J → ℂ} (t : ∀ i, regular (g i)) :
    regular (fun x => ∏ i ∈ s, g i x) :=
  tame_prod s (fun i (_ : Unit) => g i) t

def table (t : J → ℝ) (x : J → S) (g : L → Sample J → ℂ) : Table L :=
  fun s => ∫ u, ∏ i ∈ s, g i (A.readings t x u) ∂white I

def allIntegrable (t : J → ℝ) (x : J → S) (g : L → Sample J → ℂ) : Prop :=
  ∀ s : Finset L, Integrable (fun u => ∏ i ∈ s, g i (A.readings t x u)) (white I)

theorem table_agrees [DecidableEq J] (v : massive M h 0 0 = 1) (t : J → ℝ) (x : J → S)
    {g : L → Sample J → ℂ} (k : ∀ i, regular (g i)) :
    A.allIntegrable t x g ∧ A.table t x g = moment ((normal H m v).cov t x) g := by
  have q := A.finite_law v t x
  let C := (normal H m v).cov t x
  constructor
  · intro s
    have a := regular_prod s k
    obtain ⟨_,_,r⟩ := Tame.average a
    let f : Sample J → ℂ := fun z => ∏ i ∈ s, g i z
    have j : Integrable f (law C) :=
      (integrable_map_measure (show Measurable f from a.1 ()).aestronglyMeasurable
        (draw_cont C).measurable.aemeasurable).mpr (r () C ((normal H m v).corr t x)).1
    have g' : Integrable f (law ((normal H m v).cov t x)) := j
    rw [←q.map_eq] at g'
    exact (integrable_map_measure (show Measurable f from a.1 ()).aestronglyMeasurable
      q.measurable.aemeasurable).mp g'
  funext s
  have e := A.continuum_average v t x (f:=fun z => ∏ i ∈ s, g i z) ((regular_prod s k).1 ())
  exact e.trans (avg_law C ((regular_prod s k).1 ()))

end Process

end UV.LocalNormal.Spectrum
