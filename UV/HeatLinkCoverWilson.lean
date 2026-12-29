import UV.HeatLinkCoverVolume
import UV.HeatLinkCoverSkew

/-! The physical spin matrix on the cover uses the complete oriented chord, with unit phase at every real charge. The majorant is used only for estimates. -/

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

def link (a e : ℝ) (A : V → V) (x y : SpinPoint) :=
  liftedEntry a e A x.1 (y.1-x.1) x.2 y.2

variable (ha : 0<a) (e : ℝ) (hA : Continuous A)

theorem continuous_link (hA : Continuous A) (i j : Fin 4) :
    Continuous (fun p : V × V => link a e A (p.1,i) (p.2,j)) := by
  let z := fun p : V × V => p.2-p.1
  have r : Continuous z := continuous_snd.sub continuous_fst
  apply ((chord_continuous e hA).comp (continuous_fst.prodMk r)).mul
  simp only [spinKernel,diracSlash,Matrix.smul_apply,Matrix.sum_apply]
  unfold density wilsonHeatWindow
  fun_prop

theorem spin_measurable {f : SpinPoint → SpinPoint → ℂ}
    (hf : ∀ i j, Measurable (fun p : V × V => f (p.1,i) (p.2,j))) :
    Measurable (Function.uncurry f) := by
  let g := fun p : (V × V) × (Fin 4 × Fin 4) => f (p.1.1,p.2.1) (p.1.2,p.2.2)
  have h : Measurable g := measurable_from_prod_countable_left (f := g) (fun ij =>
    hf ij.1 ij.2)
  let t := fun p : SpinPoint × SpinPoint => ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have ht : Measurable t := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)
  exact Measurable.comp (g := g) (f := t) h ht

def wilson : Radial (peak a) 4 where
  nn := peak_nonneg _
  pos := by norm_num
  val := link a e A
  measurable := spin_measurable fun i j => (continuous_link e hA i j).measurable
  cost x y := (lift_entry_le ha ..).trans (fade_major ha _)

def hop := (wilson ha e hA).kernel

variable (hp : LatticePeriodic b A)
include hp

theorem anti : (hop ha e hA).Anti := by
  intro x y
  have h := reverse_chord hp e 0 x.1 y.1
  simp only [Submodule.coe_zero,zero_add] at h
  change conj (liftedEntry a e A y.1 (x.1-y.1) y.2 x.2) =
    -liftedEntry a e A x.1 (y.1-x.1) x.2 y.2
  rw [←neg_sub y.1 x.1,liftedEntry,liftedEntry,map_mul,h,spinKernel_negative_adjoint]
  simp only [Matrix.neg_apply,Matrix.conjTranspose_apply,map_neg,starRingEnd_apply,star_star,mul_neg]

theorem skew : (hop ha e hA).op.adjoint = -(hop ha e hA).op :=
  (hop ha e hA).skew (anti ha e hA hp)

end UV.SlabPhoton.Cover
