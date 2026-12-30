import UV.NeutralHeatTwoScale
import UV.AngularTraceMode

/-! Removing the angular potential increases the Dirichlet kernels,
including at the fixed outer endpoint. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

open UV.ChargedBridge UV.RadialHeatOrder UV.AngularWord

variable {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i)
variable {j : AngularCharge} (c : ChargedBasis j)

theorem step_order {t : ℝ} (ht : 0<t) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : ∀ r,0≤f r) :
    nonnegativeRadial (neutralRealResolvent b e he t (regularRadial f hf) -
      stepOp c t (regularRadial f hf)) := by
  obtain ⟨u,d,s,h⟩ := neutral_step b e he ht f hf
  obtain ⟨v,d',hv,hz,ho,H,ho'⟩ := charged_resolvent_continuous_ode (angularScale_pos j)
    c.basis (fun i => (c.energy i)⁻¹) c.eigen ht f hf
  have hpos : ∀ r∈J, 0≤v r := by
    apply UV.ExpandedPositiveRadialKernel.continuous_nonnegative_of_ae v hv
    filter_upwards [realRadialResolvent_continuous_nonnegative (angularScale_pos j)
      c.basis (fun i => (c.energy i)⁻¹) c.eigen ht f hf hp,H] with r hr hh
    rwa [hh] at hr
  have hle := shifted_dirichlet_ode_order V (potential (3*angularScale j))
    f u v d d' ht s.cont.continuousOn hv.continuousOn s.zero hz s.one ho
    (fun _ _ => div_nonneg (by norm_num) (sq_nonneg _))
    (fun _ _ => le_add_of_nonneg_right (by positivity))
    (fun r hr => hpos r (Ioo_subset_Ioc_self hr)) s.ode ho'
  rw [h]
  filter_upwards [Lp.coeFn_sub (regularRadial u s.cont) (stepOp c t (regularRadial f hf)),
    regularRadial_coe u s.cont,H,ae_restrict_mem (s:=J) measurableSet_Ioc]
    with r hsub hr hv' hmem
  rw [hsub,Pi.sub_apply,hr,show stepOp c t (regularRadial f hf) r=v r from hv']
  exact sub_nonneg.mpr (hle r (Ioc_subset_Icc_self hmem))

theorem flow_order {t : ℝ} (ht : 0<t) (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial ((flowData b e he).heat t f - (data c).heat t f) := by
  unfold RadialHeatData.heat
  apply spectral_heat_order_of_resolvents b (fun i => (e i)⁻¹) _ c.basis
    (fun i => ((c.energy i)⁻¹)⁻¹) _ ?_ ?_ ?_ ht f hf
  · intro u hu g hg
    exact neutralRealResolvent_nonnegative b e he hu g hg
  · intro u hu g hg
    exact realRadialResolvent_nonnegative (angularScale_pos j) c.basis _ c.eigen hu g hg
  intro u hu g hg
  exact bounded_operator_nonnegative_of_continuous_forcing
    (neutralRealResolvent b e he u-stepOp c u) (step_order b e he c hu) g hg

theorem neutral_dominates {t : ℝ} (ht : 0<t) :
    ∀ r∈J, ∀ x∈J, (data c).heatKernel t r x ≤ (flowData b e he).heatKernel t r x := by
  let d := flowData b e he
  let a := data c
  let L := d.heat t-a.heat t
  have hL : ∀ f,nonnegativeRadial f → nonnegativeRadial (L f) := flow_order b e he c ht
  obtain ⟨M,_,hM⟩ := d.heatKernel_uniform ht
  obtain ⟨N,_,hN⟩ := a.heatKernel_uniform ht
  have h := UV.ExpandedPositiveRadialKernel.continuous_kernel_nonnegative L hL
    (fun r x => d.heatKernel t r x - a.heatKernel t r x)
    ((d.heatKernel_continuous ht).sub (a.heatKernel_continuous ht))
    (M+N) (fun r x => (norm_sub_le _ _).trans (add_le_add (hM r x) (hN r x)))
    (fun f => by
      filter_upwards [d.heatKernel_realization ht f,a.heatKernel_realization ht f,
        Lp.coeFn_sub (d.heat t f) (a.heat t f)] with r hd ha hs
      change (d.heat t f-a.heat t f) r = _
      simp only [sub_mul,integral_sub (row_integrable d ht r f) (row_integrable a ht r f),
        hs,Pi.sub_apply,hd,ha])
  exact fun r hr x hx => sub_nonneg.mp (h r hr x hx)

end UV.NeutralGaussian
