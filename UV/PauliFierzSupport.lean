import UV.PauliFierzLaw
import Mathlib.MeasureTheory.Measure.Support

/-! Positive variance gives two distinct points of the topological support, and the same conclusion holds under probability mixtures. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def Spread (μ:Measure ℝ):Prop:=∀ c:ℝ, ¬ (∀ᵐ q ∂μ,q=c)

theorem Spread.two {μ:Measure ℝ} [IsProbabilityMeasure μ] (h:Spread μ):
    ∃ q∈μ.support,∃ r∈μ.support,q≠r:=by
  obtain ⟨q,hq⟩:=Measure.nonempty_support (show μ≠0 from NeZero.ne _)
  refine ⟨q,hq,?_⟩
  by_contra! n
  apply h q
  filter_upwards [Measure.support_mem_ae (μ:=μ)] with y hy
  exact (n _ hy).symm

theorem Spread.mix {Ω:Type} [MeasurableSpace Ω] (ν:Measure Ω) [IsProbabilityMeasure ν]
    {f:Ω→Measure ℝ} (m:Measurable f) (h:∀ x,Spread (f x)):Spread (ν.bind f):=by
  intro c hc
  obtain ⟨x,hx⟩:=(Measure.ae_ae_of_ae_bind m.aemeasurable hc).exists
  exact h x c hx

theorem Charge.rho_spread (B:Charge) (x:Slot) {e:ℝ} (p:e≠0) : Spread (B.ρ x e) := by
  intro c hc
  have i:=(B.rho_first x e).2
  rw [integral_congr_ae (show (fun q:ℝ=>q)=ᵐ[B.ρ x e] (fun _=>c) from hc),
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at i
  have k:=(B.rho_center x e).2
  have b:(fun y=>(y-B.mean x e)^2)=ᵐ[B.ρ x e] (fun _=>0):=by
    filter_upwards [hc] with y hy
    simp only [hy,i,sub_self,zero_pow (by decide:2≠0)]
  rw [integral_congr_ae b,integral_zero] at k
  exact (B.variance_strict x e p).ne k

structure Law where
  ν:Measure Depth
  prob:IsProbabilityMeasure ν
  width:Depth→Depth
  width_m:Measurable width
  moments:∀ k:ℕ,Integrable (fun r:Depth=>(r.val⁻¹)^k) ν
attribute [instance] Law.prob

def Law.slot (L:Law) (r:Depth):Slot:=(r,L.width r)
theorem Law.slot_m (L:Law): Measurable L.slot:=measurable_id.prodMk L.width_m

end UV.PauliFierz
