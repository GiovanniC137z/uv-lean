import UV.PhotonLimitApproxL2

/-! An inequality on bounded continuous pairs extends to all common square-integrable Borel functions of the two histories. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Mixed
open UV.OpticalMoment Magnetic
open scoped BoundedContinuousFunction
variable {A:Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  {ν:Measure A} {g:A→ℂ} (m:Measurable g)


variable {D:Law} {x y:D.Ω→A}
omit [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] in
theorem bracket {f h:D.Ω→ℂ} (a:MemLp f 2 D.μ) (b:MemLp h 2 D.μ):
    inner ℂ (b.toLp _) (a.toLp _)=∫ ω,f ω*conj (h ω) ∂D.μ:=by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.coeFn_toLp,b.coeFn_toLp] with ω l r
  rw [RCLike.inner_apply,l,r]

include m
theorem extend [NormalSpace A] [(D.μ.map x+D.μ.map y).WeaklyRegular]
    (hx:Measurable x) (hy:Measurable y)
    (h:∀ u:A→ᵇℂ,positive (∫ ω,u (x ω)*conj (u (y ω)) ∂D.μ))
    (a:MemLp (g ∘ x) 2 D.μ) (b:MemLp (g ∘ y) 2 D.μ):
    positive (∫ ω,g (x ω)*conj (g (y ω)) ∂D.μ):=by
  have v:MemLp g 2 (D.μ.map x+D.μ.map y):=by
    have d:=(memLp_map_measure_iff m.aestronglyMeasurable hx.aemeasurable).mpr a
    have e:=(memLp_map_measure_iff m.aestronglyMeasurable hy.aemeasurable).mpr b
    exact (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr
      (((memLp_two_iff_integrable_sq_norm d.1).mp d).add_measure
        ((memLp_two_iff_integrable_sq_norm e.1).mp e))
  obtain ⟨u,t⟩:=dense v
  have X:=transfer m hx a (Measure.le_add_right (ν':=D.μ.map y) le_rfl) t
  have Y:=transfer m hy b (Measure.le_add_left (ν':=D.μ.map x) le_rfl) t
  suffices o:positive (inner ℂ (b.toLp _) (a.toLp _)) by rw [bracket] at o;exact o
  refine positive_closure (l:=atTop) ?_ (Y.inner (𝕜:=ℂ) X)
  intro n
  rw [bracket]
  exact h _

end Mixed
end UV.PhotonLimit
