import UV.OpticalEndpointGapAttach

/-! The zero-charge preparation in a conserved sector is the reflected transfer with centrifugal coefficient j². Strict positivity is proved even for complex sign-changing radial data. -/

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
variable (M : Model false)
open Gap

open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

def sectorVac (N:ℕ) (j:Gap.Sector) (v w:RadialL2) (p:M.Path) :=
  M.weight N (M.constantPhase Unit) v w j.val (p,())

theorem sectorVac_m (N:ℕ) (j:Gap.Sector) (v w:RadialL2) :
    Measurable (M.sectorVac N j v w) :=
  (M.weight_m N (M.constantPhase Unit) v w j.val).comp (f:=fun p:M.Path=>(p,()))
    (measurable_id.prodMk measurable_const)

theorem sector_vac_bound (N:ℕ) : BoundedFibres (M.sectorVac N) M.law := by
  obtain ⟨C,_,b⟩:=M.nonzero_weight (X:=Unit) N
  obtain ⟨D,d,a⟩:=M.arbitrary_radial Power.unit C 0 zero_lt_one
  refine ⟨M.sectorVac_m N,D,d,fun j v w=>?_⟩
  have h : (∫⁻ p,‖M.sectorVac N j v w p‖ₑ ∂M.law)≤ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
    apply le_trans _ (a v w)
    apply lintegral_mono_ae
    filter_upwards [M.good] with p hp
    rw [←ofReal_norm,M.pay_one,mul_one]
    exact ENNReal.ofReal_le_ofReal (b (M.constantPhase Unit) v w j.val j.property p hp ())
  have i:Integrable (M.sectorVac N j v w) M.law:=
    ⟨(M.sectorVac_m N j v w).aestronglyMeasurable,h.trans_lt ENNReal.ofReal_lt_top⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm i,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact ⟨i,h⟩

theorem conserved_transfer (N:ℕ) (j:Gap.Sector) (v w:RadialL2) :
    (∫ p,M.sectorVac N j v w p ∂M.law)=(exp (-(energy*M.T)):ℂ)*
      (M.retained j).pairing 0 N (radial_state v) (radial_state w) := by
  let J:=M.retained j
  have e : J.geometry.map Prod.fst=M.law:=J.radial_marginal
  rw [←e,integral_map measurable_fst.aemeasurable (M.sectorVac_m N j v w).aestronglyMeasurable,
    pairing,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [J.radial_at v 0,J.radial_at w J.T] with q a b
  change M.sectorVac N j v w q.1=(exp (-(energy*M.T)):ℂ)*
    J.amplitude 0 N (radial_state v) (radial_state w) q
  rw [amplitude,halfAmp,J.entrance_value,a,b,stock,J.shift_identity,sectorVac,weight,external,
    M.sector_decomposition,Complex.ofReal_mul]
  change conj (read v (q.1.val 0))*((exp (-(energy*M.T)):ℂ)*(J.hold q.1:ℂ))*
    read w (q.1.val J.T)*J.relative N q.1 (fun _=>1)=_
  ring

theorem sector_diagonal (N:ℕ) (j:Gap.Sector) (v:RadialL2) :
    0≤(∫ p,M.sectorVac N j v v p ∂M.law).re ∧
    (∫ p,M.sectorVac N j v v p ∂M.law).im=0 ∧
    (v≠0 → 0<(∫ p,M.sectorVac N j v v p ∂M.law).re) := by
  rw [M.conserved_transfer,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    ((M.retained j).vacuum_comparison 0 N _).2.2,mul_zero]
  refine ⟨mul_nonneg (exp_nonneg _) ((M.retained j).diagonal_nn ..),rfl,fun h=>?_⟩
  have hv:radial_state v≠0 := norm_pos_iff.mp (by rw [radial_state_norm];exact norm_pos_iff.mpr h)
  exact mul_pos (exp_pos _) ((M.retained j).strict_diagonal 0 N hv).1

end Model

end UV.OpticalMoment
