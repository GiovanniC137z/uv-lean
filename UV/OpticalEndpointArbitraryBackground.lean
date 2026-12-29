import UV.OpticalEndpointArbitrarySample

/-! A Hermitian spatial hopping kernel in an arbitrary real field. No stationarity, time symmetry, or smallness condition is imposed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength


open SlabKernel

structure Background (X:Type) [MeasurableSpace X] where
  hop:ℝ→X→X→ℂ
  m:Measurable (fun p:ℝ × X × X=>hop p.1 p.2.1 p.2.2)
  C:ℝ
  nn:0≤C
  b:∀ t x y, ‖hop t x y‖≤C
  adj:∀ t x y, hop t y x=conj (hop t x y)

namespace Background
variable {X:Type} [MeasurableSpace X] (K:Background X) (μ:Measure X) [IsFiniteMeasure μ]

def atTime (t:ℝ) : Bounded X where
  val:=K.hop t
  measurable:=K.m.comp (measurable_const.prodMk measurable_id)
  bound:=K.C
  nonneg:=K.nn
  bounded:=K.b t

theorem spatial_pair (t:ℝ) (f g:Lp ℂ 2 μ) :
    ⟪operator μ (K.atTime t) f,g⟫=⟪f,operator μ (K.atTime t) g⟫ := by
  rw [operator_transpose_pair]
  have e:operator μ (K.atTime t) f=operator μ (transposeConj (K.atTime t)) f := by
    apply Lp.ext
    filter_upwards [operator_coe μ (K.atTime t) f,operator_coe μ (transposeConj (K.atTime t)) f]
      with x h u
    rw [h,u]
    exact integral_congr_ae (ae_of_all _ fun y=>congrArg (· * f y) (K.adj t y x))
  rw [e]

def applySpace (f:Sample (ℝ × X)) : Sample (ℝ × X) where
  val p:=∫ y,K.hop p.1 p.2 y*f.val (p.1,y) ∂μ
  m:=((K.m.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
    (f.m.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  C:=(K.C*f.C)*μ.real univ
  nn:=mul_nonneg (mul_nonneg K.nn f.nn) measureReal_nonneg
  b _:=norm_integral_le_of_norm_le_const (ae_of_all _ fun y=>(norm_mul_le _ _).trans
    (mul_le_mul (K.b _ _ y) (f.b _) (norm_nonneg _) K.nn))

end Background

end AllStrength

end UV.OpticalMoment
