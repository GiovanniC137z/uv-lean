import UV.OpticalEndpointArbitrarySample

/-! Spatial and temporal disintegrations of the same Hilbert space pairing on a bounded representative. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength


variable {X Y:Type} [MeasurableSpace X] [MeasurableSpace Y]
  (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsFiniteMeasure ν]
namespace Sample

def atX (f:Sample (X × Y)) (x:X) : Sample Y where
  val y:=f.val (x,y)
  m:=f.m.comp (measurable_const.prodMk measurable_id)
  C:=f.C
  nn:=f.nn
  b _:=f.b _

def atY (f:Sample (X × Y)) (y:Y) : Sample X where
  val x:=f.val (x,y)
  m:=f.m.comp (measurable_id.prodMk measurable_const)
  C:=f.C
  nn:=f.nn
  b _:=f.b _

variable (f g:Sample (X × Y))

theorem inner_space :
    ⟪f.vec (μ.prod ν),g.vec (μ.prod ν)⟫=∫ x,⟪(f.atX x).vec ν,(g.atX x).vec ν⟫ ∂μ := by
  simp_rw [pair]
  exact integral_prod _ (f.pair_int (μ.prod ν) g)

theorem inner_time :
    ⟪f.vec (μ.prod ν),g.vec (μ.prod ν)⟫=∫ y,⟪(f.atY y).vec μ,(g.atY y).vec μ⟫ ∂ν := by
  simp_rw [pair]
  exact integral_prod_symm _ (f.pair_int (μ.prod ν) g)

theorem inner_time_int :
    Integrable (fun y=>⟪(f.atY y).vec μ,(g.atY y).vec μ⟫) ν := by
  simp_rw [pair]
  exact (f.pair_int (μ.prod ν) g).integral_prod_right

theorem mass_time :
    ‖f.vec (μ.prod ν)‖^2=∫ y,‖(f.atY y).vec μ‖^2 ∂ν := by
  have h:=congrArg RCLike.re (f.inner_time μ ν f)
  rw [←integral_re (f.inner_time_int μ ν f)] at h
  simpa only [←norm_sq_eq_re_inner] using h

theorem mass_time_int :
    Integrable (fun y=>‖(f.atY y).vec μ‖^2) ν := by
  simpa only [←norm_sq_eq_re_inner] using (f.inner_time_int μ ν f).re

end Sample

end AllStrength

end UV.OpticalMoment
