import UV.SelectionFinishRatio
import UV.SelectionFinishWindow

/-! The marked law with charged terminal preparation is the true mixed
ground law r⁴v₀vq dr. Its normalization comes from propagation before
and after the mark, without a postulated stationary charged process. -/
noncomputable section
namespace UV.SeamAngular
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.OpticalPairVolume
open UV.OpticalCurrentCone UV.SeamResummed UV.NeutralTipPair
open MeasureTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace ComplexConjugate
open private UV.OpticalPairVolume.complex_multiplier from UV.NeutralFinishLimit
open private mesh_zero from UV.ContinueSeamClockLimit

def singularPairPotential (q : ℤ) (r : ℝ) := 2*(q:ℝ)^2/r^8

theorem singular_pair_data (q : ℤ) :
    Measurable (singularPairPotential q) ∧ (∀ r,0≤singularPairPotential q r) ∧
      ContinuousOn (singularPairPotential q) (Ioc 0 1) := by
  unfold singularPairPotential
  exact ⟨by fun_prop,fun _ => by positivity,continuousOn_const.div (continuousOn_id.pow _)
    (fun _ hr => pow_ne_zero _ hr.1.ne')⟩

private theorem radial_inside : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 :=
  radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo

private theorem paired_radial_test {H : ℝ→ℝ} (mh : Measurable H)
    {B : ℝ} (cap : ∀ r,H r∈Icc 0 B) :
    ∃ v : RadialL2,∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*neutralPreparedMode r := by
  have hc : ∀ᵐ r ∂radialMeasure,‖H r‖≤B :=
    .of_forall fun r => by rw [Real.norm_of_nonneg (cap r).1]; exact (cap r).2
  obtain ⟨M,hM⟩ := UV.OpticalPairVolume.complex_multiplier mh hc
  exact ⟨_,hM neutralPreparedMode⟩

/-- Exact one-mark marginal on the neutral stationary path law with
the charged terminal wave and singular angular energy after the hop. -/
theorem singular_pair_marginal {T : ℝ} (hT : 0<T) {q : ℤ} (hq : q≠0)
    {E : ℝ} {u g : ℝ→ℝ} (hU : NormalizedDirichletMode (3*seamPairScale q) E u g)
    (f : ℝ→ℝ) (mf : Measurable f) {C : ℝ} (cap : ∀ r,f r∈Icc 0 C)
    (fr : ∀ r ∈ Ioo 0 1,(r^2*neutralProfile r)*f r=u r) :
    ∀ s ∈ Ioo 0 T, ∀ H : ℝ → ℝ, Measurable H → ContinuousOn H (Ioc 0 1) →
      ∀ B, (∀ r, H r ∈ Icc 0 B) →
        (∫ p, H (p.val s) * selectionSlabWeight (singularPairPotential q) f s p ∂neutralContinuousRadialLaw hT) =
          exp ((T-s)*(neutralFrequency^2-E)) *
            ∫ r, H r*(r^2*neutralProfile r)*u r ∂radialMeasure := by
  intro s hs H mH cH B bH
  obtain ⟨m,p,c⟩ := singular_pair_data q
  have hj := seam_pair_scale_pos hq
  obtain ⟨F,hz,hx⟩ := selection_charge_green (by positivity) hU
  let z := radialComplexLift F
  let x := complexNeutralGreen z
  have eq : ∀ᵐ r ∂radialMeasure,z r=((E-singularPairPotential q r:ℝ):ℂ)*x r := by
    filter_upwards [hz,hx] with r hz' hx'
    have v : (3*seamPairScale q)^2/r^8=singularPairPotential q r := by
      exact add_left_cancel (seam_pair_radial_potential q r)
    change z r=(((E-(3*seamPairScale q)^2/r^8)*u r:ℝ):ℂ) at hz'
    change x r=(u r:ℂ) at hx'
    rw [hz',v,hx',Complex.ofReal_mul]
  have hxf : ∀ᵐ r ∂radialMeasure,x r=((r^2*neutralProfile r*f r:ℝ):ℂ) := by
    filter_upwards [hx,radial_inside] with r h hr
    rw [fr r hr]
    exact h
  obtain ⟨v,hv⟩ := paired_radial_test mH bH
  have pair : ⟪v,x⟫ = (↑(∫ r, H r*(r^2*neutralProfile r)*u r ∂radialMeasure):ℂ) := by
    rw [L2.inner_def,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hv,hx,neutral_prepared_mode_coe] with r h1 h2 h3
    change x r=(u r:ℂ) at h2
    rw [RCLike.inner_apply,h1,h2,h3,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
    push_cast
    ring
  obtain ⟨k,ck,dk⟩ := selection_mesh hT hs
  have ht := selection_slab_transfer _ m p H f mH mf bH cap hT hs c cH v x hv hxf k ck dk
  have he : 0≤E := (by positivity : 0≤2+(3*seamPairScale q)^2).trans hU.energy_floor.le
  have hp := selection_product_limit _ m p (fun n => T/2^n) (fun _ => by positivity)
    (mesh_zero T) k dk F he eq
  have lhs := ((Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
    (dk.mul_const (neutralFrequency^2))).mul ((innerSL ℂ v).continuous.continuousAt.tendsto.comp hp)
  have same := tendsto_nhds_unique ht lhs
  apply Complex.ofReal_injective
  refine same.trans ?_
  change (exp ((T-s)*neutralFrequency^2):ℂ)*⟪v,exp (-(T-s)*E) • x⟫=_
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,pair]
  change (exp ((T-s)*neutralFrequency^2):ℂ)*((exp (-(T-s)*E):ℂ)*_)=_
  rw [←mul_assoc,←Complex.ofReal_mul,←exp_add,←Complex.ofReal_mul,
    show (T-s)*neutralFrequency^2+ -(T-s)*E=(T-s)*(neutralFrequency^2-E) by ring]

end UV.SeamAngular
