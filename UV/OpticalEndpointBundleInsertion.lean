import UV.OpticalEndpointBundleRay
import UV.OpticalEndpointBundleDisplacement
import UV.OpticalEndpointOrderedSource

/-! The nonzero modes are the same rephased scalar and transverse Wilson derivatives as in the ordered slab. The harmonic interval is paired with the chord projected on a Cartesian unit vector. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open UV.SlabPhoton.Vacuum
open Gap Magnetic
variable (V:ℝ) (p:M.Path) (hp:M.inside p) (h:Gap.envelope p≠⊤)

abbrev Polarization := Option (Fin 3) ⊕ Fin 3
def electric (a:Address) (k:LiftIndex) (z:Photon) : Polarization→ℂ
  | .inl d=>M.sourceWave p a k z d
  | .inr i=>M.harmonic V 0 a.1 z * (inner ℝ (axis i).val (M.cord a.2.1 a.2.2 k):ℂ)

theorem electric_m {Ω:Type} [MeasurableSpace Ω] {q:Ω→M.Path} {a:Ω→Address} {k:Ω→LiftIndex}
    {z:Ω→Photon} (mq:Measurable q) (ma:Measurable a) (mk:Measurable k) (mz:Measurable z)
    (d:Polarization) :
    Measurable (fun r=>M.electric V (q r) (a r) (k r) (z r) d) := by
  cases d with
  | inl i=>exact M.source_m mq ma mk mz i
  | inr i=>
    have u:=((ma.snd.snd.sub ma.snd.fst).add ((measurable_of_countable M.cover).comp mk))
    have c:Continuous (fun x:Spatial=>inner ℝ (axis i).val x):=by fun_prop
    exact ((M.harmonic_m V).comp ((measurable_const (a:=(0:ℝ))).prodMk (ma.fst.prodMk mz))).mul
      (Complex.measurable_ofReal.comp (c.measurable.comp u))

def electricC := 2+2*√M.κ
theorem electric_nonneg : 0≤M.electricC:=by unfold electricC;positivity

theorem source_scalar (v:0<V) (t:ℝ) (x y:Spatial) (k:LiftIndex) (z:Photon) :
    ‖M.electric V p (t,x,y) k z (.inl none)‖≤
      M.electricC*M.ray V p hp h z*M.relativeLength p t x y k := by
  rw [electric,sourceWave,norm_mul,face_norm,gauss_norm,mul_comm]
  have b:‖M.placeWave z.1 x-M.placeWave z.1 y‖≤M.electricC:=
    (norm_sub_le ..).trans (by rw [M.placeWave_unit,M.placeWave_unit,electricC];linarith [sqrt_nonneg M.κ])
  exact (mul_le_mul b (M.ray_bounds V p hp h v (M.clip_in t) z).2.1
    (M.coulomb_nn ..) M.electric_nonneg).trans
      (le_mul_of_one_le_right (mul_nonneg M.electric_nonneg (M.ray_nn ..)) (M.relative_one ..))

end Model

end UV.OpticalMoment
