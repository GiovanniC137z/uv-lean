import UV.HeatLinkCoverTranslate
import UV.HeatLinkCoverResolvent

/-! Simultaneous translation by a lattice period preserves the actual cover inverse and its continuous remainder. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
open Periodic
local notation "μ₀" => (volume.prod (Measure.count : Measure (Fin 4)) : Measure SpinPoint)
local notation "H₀" => Lp ℂ 2 μ₀
variable {b : Frame} {a m v η : ℝ} {A : V → V}
variable (ha : 0<a) (e : ℝ) (hA : Continuous A)
variable (hp : LatticePeriodic b A) (hv : 0<v)

def slide (u : V) : SpinPoint ≃ᵐ SpinPoint :=
  (MeasurableEquiv.addLeft u).prodCongr (MeasurableEquiv.refl (Fin 4))

theorem slide_mp (u : V) : MeasurePreserving (slide u) μ₀ μ₀ :=
  (measurePreserving_add_left volume u).prod (MeasurePreserving.id Measure.count)

theorem slide_add (u w : V) (x : SpinPoint) :
    slide u (slide w x) = slide (u+w) x := by
  change (u+(w+x.1),x.2)=(u+w+x.1,x.2)
  rw [add_assoc]

def Preserved (b : Frame) (K : SpinPoint → SpinPoint → ℂ) :=
  ∀ w : Net b, ∀ x y : SpinPoint, K (slide w x) (slide w y) = K x y

include hp in
theorem periodic_link (a : ℝ) : Preserved b (link a e A) := by
  intro w x y
  change liftedEntry a e A (w+x.1) (w+y.1-(w+x.1)) x.2 y.2 =
    liftedEntry a e A x.1 (y.1-x.1) x.2 y.2
  rw [add_sub_add_left_eq_sub,liftedEntry,liftedEntry]
  unfold chordPhase
  simp_rw [add_assoc (w:V) x.1,hp w]

def period (w : Net b) : (hop ha e hA).Symmetry where
  shift := slide w
  mp := slide_mp w
  holds := periodic_link e hp a w

theorem simultaneous : Preserved b (L ha e hA hp hv) := fun w =>
  (period ha e hA hp w).periodic (anti ha e hA hp) hv

def remainder (m : ℝ) (hm : 0 < m) (p : m ≤ v) :
    Radial (cost a m*v⁻¹^2) (rate a m) where
  nn := mul_nonneg (cost_nn _ hm) (sq_nonneg _)
  pos := rate_pos _ hm
  val := L ha e hA hp (hm.trans_le p)
  measurable := spin_measurable fun i j => (joint ha e hA hp (hm.trans_le p) i j).measurable
  cost := entry ha e hA hp hm p

end UV.SlabPhoton.Cover
