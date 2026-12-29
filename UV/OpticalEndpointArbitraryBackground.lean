import UV.OpticalEndpointArbitrarySample

/-! A spatial hopping block and its adjoint in an arbitrary real field. No stationarity, time symmetry, or smallness condition is imposed. -/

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

structure Entry (X:Type) [MeasurableSpace X] where
  hop:ℝ→X→X→ℂ
  m:Measurable (fun p:ℝ × X × X=>hop p.1 p.2.1 p.2.2)
  C:ℝ
  nn:0≤C
  b:∀ t x y, ‖hop t x y‖≤C


namespace Entry
variable {X:Type} [MeasurableSpace X] (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

def atTime (t:ℝ) : Bounded X where
  val:=K.hop t
  measurable:=K.m.comp (measurable_const.prodMk measurable_id)
  bound:=K.C
  nonneg:=K.nn
  bounded:=K.b t

def dagger : Entry X where
  hop t x y:=conj (K.hop t y x)
  m:=Complex.continuous_conj.measurable.comp
    (K.m.comp (measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)))
  C:=K.C
  nn:=K.nn
  b t x y:=by rw [Complex.norm_conj];exact K.b t y x

theorem reverse : K.dagger.dagger=K := by
  cases K
  simp [dagger]

theorem space_pair (t:ℝ) (f g:Lp ℂ 2 μ) :
    ⟪operator μ (K.atTime t) f,g⟫=⟪f,operator μ (K.dagger.atTime t) g⟫ := by
  rw [←inner_conj_symm,operator_transpose_pair,inner_conj_symm]
  rfl

def applySpace (f:Sample (ℝ × X)) : Sample (ℝ × X) where
  val p:=∫ y,K.hop p.1 p.2 y*f.val (p.1,y) ∂μ
  m:=((K.m.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
    (f.m.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  C:=(K.C*f.C)*μ.real univ
  nn:=mul_nonneg (mul_nonneg K.nn f.nn) measureReal_nonneg
  b _:=norm_integral_le_of_norm_le_const (ae_of_all _ fun y=>(norm_mul_le _ _).trans
    (mul_le_mul (K.b _ _ y) (f.b _) (norm_nonneg _) K.nn))

end Entry

structure Background (X:Type) [MeasurableSpace X] extends Entry X where
  adj:∀ t x y, hop t y x=conj (hop t x y)

namespace Background
variable {X:Type} [MeasurableSpace X] (K:Background X) (μ:Measure X) [IsFiniteMeasure μ]
instance : Coe (Background X) (Entry X):=⟨toEntry⟩

theorem self : K.toEntry.dagger=K.toEntry := by
  obtain ⟨⟨h,m,c,nn,b⟩,a⟩:=K
  dsimp [Entry.dagger]
  congr 1
  exact funext fun t=>funext fun x=>funext fun y=>(a t y x).symm

theorem spatial_pair (t:ℝ) (f g:Lp ℂ 2 μ) :
    ⟪operator μ (K.atTime t) f,g⟫=⟪f,operator μ (K.atTime t) g⟫ := by
  rw [K.toEntry.space_pair,K.self]

end Background

end AllStrength

end UV.OpticalMoment