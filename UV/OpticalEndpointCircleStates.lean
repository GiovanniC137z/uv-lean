import UV.OpticalEndpointCircleSharing

/-! Arbitrary normal vectors in the unitary ground coordinate. The radial and Haar square norms are the actual sections of one product L² space. -/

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

abbrev State := Lp ℂ 2 stationary

theorem state_m (v : State) : Measurable (v : Polar→ℂ) := (Lp.stronglyMeasurable v).measurable
theorem state_int (v : State) : Integrable (fun a=>‖v a‖^2) stationary :=
  (Lp.memLp v).norm.integrable_sq
theorem state_sq (v : State) : (∫ a,‖v a‖^2 ∂stationary)=‖v‖^2 := by
  have e := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) v v)
  rw [←integral_re (L2.integrable_inner (𝕜:=ℂ) v v)] at e
  simpa only [←norm_sq_eq_re_inner] using e.symm

def profile (v : State) : Boundary where
  f r:=sqrt (∫ θ,‖v (r,θ)‖^2 ∂haar)
  nn _:=sqrt_nonneg _
  m:=(((state_m v).norm.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right' (ν:=haar)).measurable.sqrt
  sq:=by
    have h (r : ℝ) : 0≤∫ θ,‖v (r,θ)‖^2 ∂haar := integral_nonneg fun _=>sq_nonneg _
    simp only [Real.sq_sqrt (h _)]
    exact (state_int v).integral_prod_left

theorem profile_norm (v : State) : UV.OpticalMoment.size (profile v)=‖v‖ := by
  have h (r : ℝ) : 0≤∫ θ,‖v (r,θ)‖^2 ∂haar := integral_nonneg fun _=>sq_nonneg _
  simp only [UV.OpticalMoment.size,profile,Real.sq_sqrt (h _)]
  rw [←integral_prod _ (state_int v),state_sq,Real.sqrt_sq (norm_nonneg _)]

def valid (v : State) (r : ℝ) := MemLp (fun θ=>v (r,θ)) 2 haar

theorem sections (v : State) : ∀ᵐ r ∂UV.OpticalMoment.law,valid v r := by
  filter_upwards [(state_int v).prod_right_ae] with r hr
  exact (memLp_two_iff_integrable_sq_norm
    ((state_m v).comp measurable_prodMk_left).aestronglyMeasurable).mpr hr

theorem translated_section {v : State} {r : ℝ} (h : valid v r) (u : Theta) :
    MemLp (fun θ=>v (r,θ+u)) 2 haar ∧
    sqrt (∫ θ,‖v (r,θ+u)‖^2 ∂haar)=(profile v).f r := by
  have mp := measurePreserving_add_right haar u
  exact ⟨(show MemLp (fun θ=>v (r,θ)) 2 haar from h).comp_measurePreserving mp,
    congrArg sqrt (mp.integral_comp (Homeomorph.addRight u).measurableEmbedding (fun θ=>‖v (r,θ)‖^2))⟩

theorem haar_cost {v w : State} {r s : ℝ} (hv : valid v r) (hw : valid w s) (u y : Theta) :
    (∫⁻ θ,‖v (r,θ+u)‖ₑ*‖w (s,θ+y)‖ₑ ∂haar)
      ≤ ENNReal.ofReal ((profile v).f r*(profile w).f s) := by
  obtain ⟨a,c⟩:=translated_section hv u
  obtain ⟨b,d⟩:=translated_section hw y
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun θ=>‖v (r,θ+u)‖) (g:=fun θ=>‖w (s,θ+y)‖) (ae_of_all haar fun _=>norm_nonneg _)
    (ae_of_all haar fun _=>norm_nonneg _) (by simpa using a.norm) (by simpa using b.norm)
  have i : Integrable (fun θ=>v (r,θ+u)*w (s,θ+y)) haar := a.integrable_mul b
  simp_rw [←enorm_mul]
  rw [←ofReal_integral_norm_eq_lintegral_enorm i]
  apply ENNReal.ofReal_le_ofReal
  simpa only [norm_mul,Real.rpow_two,←Real.sqrt_eq_rpow,c,d] using h

end Model

end UV.OpticalMoment
