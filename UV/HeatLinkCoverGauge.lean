import UV.HeatLinkCoverDecay
import UV.HeatLinkVariationLift

/-! Subtracting a constant from the varied real connection is implemented by a bounded unitary multiplier on the cover. -/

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
open UV.RelativeSoft.Chord UV.HeatBulk.Variation

def residual (F : Connection b) (c : V) : Connection b where
  A x := F.A x - c
  ha := F.ha.sub continuous_const
  M := F.M + ‖c‖
  hm := add_nonneg F.hm (norm_nonneg _)
  hb x := (norm_sub_le _ _).trans (add_le_add (F.hb _) le_rfl)
  smooth := F.smooth.sub contDiff_const
  periodic w x := by simp only [F.periodic w x]

def character (p : ℝ) (c : V) : Weight SpinPoint where
  val x := unit (p * inner ℝ x.1 c)
  measurable := by unfold unit; fun_prop
  finite := ⟨1,fun _ => (unit_size _).le⟩

variable (F B : Connection b) (t : ℝ) (c : V)

theorem sub_line (x z : V) :
    line (shift F B t).A x z =
      line (shift F (residual B c) t).A x z + t * inner ℝ z c := by
  let f := fun s : ℝ => inner ℝ z ((shift F B t).A (x+s • z))
  have eq (s : ℝ) :
      inner ℝ z ((shift F (residual B c) t).A (x+s • z)) =
        f s - t * inner ℝ z c := by
    simp only [f,shift,residual,smul_sub,inner_add_right,inner_sub_right,real_inner_smul_right]
    abel
  have r : Continuous f := (continuous_const.inner (𝕜:=ℝ)
    ((shift F B t).ha.comp (continuous_const.add (continuous_id.smul continuous_const))))
  unfold line
  simp_rw [eq]
  rw [intervalIntegral.integral_sub (r.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp [f]

theorem phase (x y : V) :
    chordPhase e (shift F (residual B c) t).A x (y-x) * unit (e*t*inner ℝ y c) =
    unit (e*t*inner ℝ x c) * chordPhase e (shift F B t).A x (y-x) := by
  change unit (e*line (shift F (residual B c) t).A x (y-x)) * _ =
    _ * unit (e*line (shift F B t).A x (y-x))
  rw [←unit_add,←unit_add,sub_line F B t c,inner_sub_left]
  congr 1
  ring

theorem gauge : (character (e*t) c).Moves (hop ha e (shift F B t).ha)
    (hop ha e (shift F (residual B c) t).ha) := by
  intro x y
  change liftedEntry a e (shift F (residual B c) t).A x.1 (y.1-x.1) x.2 y.2 *
    unit (e*t*inner ℝ y.1 c) =
    unit (e*t*inner ℝ x.1 c) * liftedEntry a e (shift F B t).A x.1 (y.1-x.1) x.2 y.2
  rw [liftedEntry,liftedEntry,mul_right_comm,phase,mul_assoc]

end UV.SlabPhoton.Cover
