import UV.OpticalEndpointCircleStrict
import UV.OpticalEndpointGapDirect

/-! Return to the complex radial vectors in Lebesgue coordinates. The auxiliary angle is integrated out exactly, and the sector coefficient is the prescribed integer squared. -/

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

def lifted (v:RadialL2) (a:Polar) := read v a.1
theorem lifted_m (v:RadialL2) : Measurable (lifted v) := (read_m v).comp measurable_fst
theorem lifted_two (v:RadialL2) : MemLp (lifted v) 2 stationary := by
  apply (memLp_two_iff_integrable_sq_norm (lifted_m v).aestronglyMeasurable).mpr
  simp only [lifted,read_norm]
  have i:Integrable (fun r=>(endpoint v).f r^2) (stationary.map Prod.fst) := by
    rw [show stationary.map Prod.fst=UV.OpticalMoment.law from Measure.fst_prod];exact (endpoint v).sq
  exact i.comp_measurable measurable_fst

def radial_state (v:RadialL2) : State := (lifted_two v).toLp _
theorem lifted_ae (v:RadialL2) : (radial_state v:Polar→ℂ)=ᵐ[stationary] lifted v :=
  (lifted_two v).coeFn_toLp
theorem radial_state_norm (v:RadialL2) : ‖radial_state v‖=‖v‖ := by
  have e : (∫ a,‖radial_state v a‖^2 ∂stationary)=
      ∫ r,(endpoint v).f r^2 ∂UV.OpticalMoment.law := by
    rw [integral_congr_ae ((lifted_ae v).mono fun _ h=>congrArg (fun z:ℂ=>‖z‖^2) h)]
    have m:Measurable (fun r=>(endpoint v).f r^2):=(endpoint v).m.pow_const _
    have u:=integral_map (μ:=stationary) measurable_fst.aemeasurable m.aestronglyMeasurable
    rw [show stationary.map Prod.fst=UV.OpticalMoment.law from Measure.fst_prod] at u
    refine Eq.trans ?_ u.symm
    apply integral_congr_ae
    filter_upwards with a
    exact congrArg (fun t:ℝ=>t^2) (read_norm v a.1)
  rw [←endpoint_norm v,UV.OpticalMoment.size,←e,state_sq,sqrt_sq (norm_nonneg _)]

theorem radial_at (v:RadialL2) (t:ℝ) :
    ∀ᵐ q ∂M.geometry,radial_state v (M.endAt t q)=read v (q.1.val t) := by
  have h:∀ᵐ a ∂M.geometry.map (M.endAt t),radial_state v a=lifted v a := by
    rw [M.here];exact lifted_ae v
  exact ae_of_ae_map (M.end_m t).aemeasurable h

def retained (j:Gap.Sector) : Model false :=
  {M with barrier:=⟨(j.val:ℝ)^2,zero_lt_one.trans_le (sector_gap j.property)⟩}

theorem shift_identity (q:M.History) : M.shift 0 q=fun _=>1 := by
  ext t
  simp [shift]

theorem sector_decomposition (j:Gap.Sector) (p:M.Path) :
    M.angular j.val p=exp (-(energy*M.T))*(M.retained j).hold p := by
  rw [angular,neg_add,exp_add]
  rfl

end Model

end UV.OpticalMoment
