import UV.OpticalEndpointOrderedBand

/-! The kernel product acts on each fixed spatial mode by the ordered time product. The identity holds for arbitrary continuous radial histories. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open SlabKernel
variable (k:Site)
theorem sew_transport {P N:Bounded TwoBandPoint} {A D:Bounded ℝ}
    (h:M.transport k P A) (e:M.transport k N D) :
    M.transport k (sew M.boxLaw P N) (sew M.slab A D) := by
  intro t x hx s
  let f:=fun q:Spatial × TwoBandPoint=>(P.val (t,x) q.2 * N.val q.2 (s,q.1))*M.placeWave k q.1
  have m:Measurable f:=((P.measurable.comp (measurable_const.prodMk measurable_snd)).mul
    (N.measurable.comp (measurable_snd.prodMk
      (measurable_const.prodMk measurable_fst)))).mul ((M.placeWave_c k).measurable.comp measurable_fst)
  have i:Integrable f (M.cellLaw.prod M.boxLaw):=by
    refine Integrable.of_bound m.aestronglyMeasurable (P.bound*N.bound) (ae_of_all _ fun q=>?_)
    simp only [f,norm_mul,M.placeWave_unit,mul_one]
    exact mul_le_mul (P.bounded ..) (N.bounded ..) (norm_nonneg _) P.nonneg
  change (∫ y,(∫ z,P.val (t,x) z*N.val z (s,y) ∂M.boxLaw)*M.placeWave k y ∂M.cellLaw)=
    (∫ u,A.val t u*D.val u s ∂M.slab)*M.placeWave k x
  simp_rw [←integral_mul_const]
  rw [integral_integral_swap i,integral_prod _ i.integral_prod_right]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_right_comm (A.val t u),←h t x hx u,←integral_mul_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem M.cell_m] with y hy
  simp only [f,mul_assoc,integral_const_mul,e u y hy s]
  ring

theorem odd_transport (p:M.Path) (hp:M.inside p) (n:ℕ) :
    let K:=M.slabHop p noField 0 hp
    let A:=M.band p k
    M.transport k (oddChain M.boxLaw (K false) (K true) n) (oddChain M.slab (A false) (A true) n) := by
  intro K A
  induction n with
  | zero=>exact M.band_transport p k hp false
  | succ n ih=>
    exact M.sew_transport k (M.band_transport p k hp false)
      (M.sew_transport k (M.band_transport p k hp true) ih)

end Model

end UV.OpticalMoment
