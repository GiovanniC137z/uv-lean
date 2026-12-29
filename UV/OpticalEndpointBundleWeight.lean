import UV.OpticalEndpointBundleRates
import UV.OpticalEndpointCircleTransfer

/-! The full angular contraction with any square-integrable pair of endpoint vectors. The factor multiplying the trace norm depends only on the given radial price and determinant strength. -/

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



open Gap
variable {f:M.Path→ℝ} (a:M.Affordable f) (A:ℝ)

def tilted (f:M.Path→ℝ) (p:M.Path):= f p*exp (A*M.B p)
include a
theorem tilted_nn (p:M.Path) : 0≤M.tilted A f p:=mul_nonneg (a.2.1 _) (exp_nonneg _)

theorem tilted_m : Measurable (M.tilted A f) := a.1.mul (measurable_const.mul M.B_m).exp

theorem tilted_bound :
    ∃ D:ℝ,0≤D ∧ ∀ v w:State,
      (∫⁻ p,ENNReal.ofReal ((profile v).f (p.val 0)*(profile w).f (p.val M.T))*
        ENNReal.ofReal (M.tilted A f p) ∂M.law)≤ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  obtain ⟨L,h,b⟩:=observation_bound M.ht
  let g:=M.tilted A f
  have i:MemLp g 2 M.law:=by simpa only [pow_one] using a.2.2 1 A
  let R:=sqrt (∫ p,g p^2 ∂M.law)
  have z:0≤R:=sqrt_nonneg _
  refine ⟨L*R,by positivity,fun v w=>?_⟩
  obtain ⟨j,s⟩:=b (profile v) (profile w)
  rw [profile_norm,profile_norm] at s
  let r:=observations (T:=M.T) (profile v) (profile w)
  have k:Integrable (fun p=>r p*g p) M.law:=j.integrable_mul i
  change (∫⁻ p,ENNReal.ofReal (r p)*ENNReal.ofReal (g p) ∂M.law)≤_
  have nr (p:M.Path):0≤r p:=obs_nn ..
  have ng (p:M.Path):0≤g p:=M.tilted_nn a A p
  simp_rw [←ENNReal.ofReal_mul (nr _)]
  rw [←ofReal_integral_eq_lintegral_ofReal k (ae_of_all _ fun p=>mul_nonneg (nr p) (ng p))]
  have y:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=r) (g:=g) (ae_of_all M.law nr) (ae_of_all M.law ng)
    (by simpa using j) (by simpa using i)
  simp only [rpow_two,←sqrt_eq_rpow] at y
  apply ENNReal.ofReal_le_ofReal
  refine (y.trans (mul_le_mul_of_nonneg_right s z)).trans_eq ?_
  ring

theorem polar_bound :
    ∃ D:ℝ,0≤D ∧ ∀ v w:State,
      (∫⁻ q,M.mass v w q*ENNReal.ofReal (M.tilted A f q.1) ∂M.geometry)≤
        ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  obtain ⟨D,d,h⟩:=M.tilted_bound a A
  refine ⟨D,d,fun v w=>?_⟩
  have m : Measurable (fun q : M.History=>M.mass v w q*ENNReal.ofReal (M.tilted A f q.1)) :=
    (M.mass_m v w).mul ((M.tilted_m a A).ennreal_ofReal.comp measurable_fst)
  rw [M.integrate_geo m]
  apply le_trans _ (h v w)
  apply lintegral_mono_ae
  filter_upwards [M.mass_cost v w] with p hp
  refine le_trans ?_ ((lintegral_const (μ:=noise) _).trans (by rw [measure_univ,mul_one])).le
  apply lintegral_mono
  intro z
  change (∫⁻ θ,M.mass v w (M.plant p z θ)*ENNReal.ofReal (M.tilted A f p) ∂haar)≤_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' (hp z) le_rfl

end Model

end UV.OpticalMoment
