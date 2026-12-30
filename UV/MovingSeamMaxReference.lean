import UV.MovingSeamMaxTestsHeat

/-! Compare endpoint tests at a positive lag with a fixed continuous neutral path. At mesh size T/2ⁿ the first edge lives on that same slab. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

open private UV.OpticalPairVolume.node UV.OpticalPairVolume.block_span from UV.ClosedFinishLag
open private UV.SeamAngular.node from UV.ContinueSeamClockLimit

theorem neutral_edge (ht : 0 < T) :
    (neutralContinuousRadialLaw ht).map (fun p => (p.val 0,p.val T)) =
      neutralGroundPairLaw T := by
  have h := UV.OpticalPairVolume.block_span ht (n:=0) (i:=0) (j:=1) (by decide) (by decide)
  simpa only [UV.OpticalPairVolume.node,UV.SeamAngular.node,Nat.cast_one,Nat.cast_zero,pow_zero,
    mul_one,mul_zero,div_one,sub_self,sub_zero] using h

theorem first_edge (ht : 0 < T) (m : ℕ) :
    (neutralContinuousRadialLaw ht).map (fun p => (p.val (tick T m),p.val 0)) =
      neutralGroundPairLaw (tick T m) := by
  have h : 1 ≤ (2:ℕ)^m := by exact Nat.one_le_pow _ _ (by decide)
  have e := neutral_grid_edge (tick_pos ht m) (n:=2^m) (i:=0) h
  rw [←show (neutralContinuousRadialLaw ht).map (forward T m) =
    neutralGridLaw (tick T m) (2^m) from forward_law ht m,
    Measure.map_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (forward_m T m)] at e
  simpa [Function.comp_def,forward,tick,min_eq_left h] using e

theorem ratio_small : Small f.f := small_interval f.m f.cap

open private UV.OpticalPairVolume.smooth_neutral_mode from UV.OpticalVolumeHeatLaw

theorem ratio_continuous (hr : r ∈ Ioo (0:ℝ) 1) : ContinuousAt f.f r := by
  have hc : ContinuousAt (fun x => mode x/baseScale) r :=
    ((UV.OpticalPairVolume.smooth_neutral_mode neutralFrequency).continuous.div_const _).continuousAt
  have hd : ContinuousAt unitWave r := hc.congr
    (by filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx; exact (wave_read hx).symm)
  refine (((a.eigen.first _ hr).continuousAt.div hd (wave_pos hr).ne')).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
  exact (div_eq_iff (wave_pos hx).ne').mpr (by rw [mul_comm,f.fits _ hx])

end UV.MovingChargedDepth.Maximal
