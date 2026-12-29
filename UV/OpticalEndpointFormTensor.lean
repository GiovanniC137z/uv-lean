import UV.ContinueGaugeRootHermiteBasis
import UV.ZeroKuboProduct

/-! Finite-coordinate tensors in the infinite Gaussian probability space of the transverse photon modes. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.RootMagnetic UV.SlabPhoton ProbabilityTheory
namespace Band
namespace Oscillator
variable {I:Type} [DecidableEq I]

abbrev Field (I:Type):=Lp ℂ 2 (white I)
abbrev One:=OpeningGaussianCarrier

omit [DecidableEq I] in
theorem product {𝕜:Type} [RCLike 𝕜] (s:Finset I)
    (f:I→ℝ→𝕜) (h:∀ i,Integrable (f i) openingGaussianLaw):
    Integrable (fun x:I→ℝ=>∏ i∈s,f i (x i)) (white I) ∧
    (∫ x:I→ℝ,∏ i∈s,f i (x i) ∂white I)=∏ i∈s,∫ t,f i t ∂openingGaussianLaw:=by
  let g:=fun i:s=>f i.val
  have a:Integrable (fun x:s→ℝ=>∏ i,g i (x i)) (iid s):=
    Integrable.fintype_prod (fun i:s=>h i.val)
  have e:(fun x:I→ℝ=>∏ i∈s,f i (x i))=(fun y:s→ℝ=>∏ i,g i (y i)) ∘ s.restrict:=by
    funext x;exact (s.prod_attach (fun i=>f i (x i))).symm
  rw [e]
  refine ⟨(restriction s).integrable_comp_of_integrable a,?_⟩
  exact (integral_restrict_infinitePi (fun _:I=>openingGaussianLaw) a.aestronglyMeasurable).trans
    ((integral_fintype_prod_eq_prod g).trans (s.prod_attach (fun i=>∫ t,f i t ∂openingGaussianLaw)))

omit [DecidableEq I] in
theorem tensor_mem (s:Finset I) (u:I→One):
    MemLp (fun x:I→ℝ=>∏ i∈s,u i (x i)) 2 (white I):=by
  refine (memLp_two_iff_integrable_sq_norm
    (Finset.measurable_prod s (fun i _=>(Lp.stronglyMeasurable (u i)).measurable.comp
      (measurable_pi_apply i))).aestronglyMeasurable).mpr ?_
  simp only [norm_prod,←Finset.prod_pow]
  exact (product s (fun i t=>‖u i t‖^2) (fun i=>
    (Lp.memLp (u i)).integrable_norm_pow (p:=2) (by norm_num))).1

def tensor (s:Finset I) (u:I→One):Field I:=(tensor_mem s u).toLp _

omit [DecidableEq I] in
theorem tensor_ae (s:Finset I) (u:I→One):
    ⇑(tensor s u) =ᵐ[white I] fun x=>∏ i∈s,u i (x i):=MemLp.coeFn_toLp _

omit [DecidableEq I] in
theorem tensor_pair (s:Finset I) (u v:I→One):
    ⟪tensor s u,tensor s v⟫=∏ i∈s,⟪u i,v i⟫:=by
  have p:=product s (fun i t=>⟪u i t,v i t⟫) (fun i=>L2.integrable_inner (𝕜:=ℂ) _ _)
  rw [L2.inner_def]
  simp_rw [L2.inner_def (𝕜:=ℂ) (u _) (v _)]
  apply Eq.trans _ p.2
  apply integral_congr_ae
  filter_upwards [tensor_ae s u,tensor_ae s v] with x a b
  simp only [a,b,RCLike.inner_apply,map_prod,Finset.prod_mul_distrib]

end Oscillator
end Band

end UV.WilsonForm
