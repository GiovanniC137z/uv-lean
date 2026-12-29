import UV.LocalNormalRegion

/-! Unit Jacobian change to midpoint and displacement, followed by compression of the two actual endpoints to a convex region. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field


def coordinates (p:S × S):S × S:=((1/2:ℝ) • (p.1+p.2),p.1-p.2)

theorem preserve:MeasurePreserving coordinates (volume.prod volume) (volume.prod volume):=by
  have a:MeasurePreserving (fun p:S × S=>(p.1,p.1-p.2)) (volume.prod volume)
      (volume.prod volume):=(MeasurePreserving.id volume).skew_product
    (g:=fun x y:S=>x-y) (by fun_prop) (ae_of_all _ (Measure.map_sub_left_eq_self volume))
  have b:MeasurePreserving (fun p:S × S=>(p.1,(-1/2:ℝ) • p.1+p.2))
      (volume.prod volume) (volume.prod volume):=(MeasurePreserving.id volume).skew_product
    (g:=fun z x:S=>(-1/2:ℝ) • z+x) (by fun_prop)
    (ae_of_all _ (fun _=>map_add_left_eq_self volume _))
  have e:coordinates=Prod.swap ∘ ((fun p:S × S=>(p.1,(-1/2:ℝ) • p.1+p.2)) ∘
      (Prod.swap ∘ (fun p:S × S=>(p.1,p.1-p.2)))):=by
    funext p
    apply Prod.ext
    · dsimp [coordinates];module
    rfl
  rw [e]
  exact Measure.measurePreserving_swap.comp (b.comp (Measure.measurePreserving_swap.comp a))

namespace Region
variable (B:Region)

theorem compress {f:S × S→ℝ} (m:Measurable f) (n:∀ z,0≤f z)
    (i:Integrable f (B.μ.prod volume)):
    Integrable (f ∘ coordinates) (B.μ.prod B.μ) ∧
    (∫ z,f (coordinates z) ∂B.μ.prod B.μ)≤∫ z,f z ∂B.μ.prod volume:=by
  let U:=B.set ×ˢ univ (α:=S)
  have h:MeasurableSet U:=B.measurable.prod MeasurableSet.univ
  have g:=m.indicator h
  rw [μ,Measure.restrict_prod_eq_prod_univ] at i
  have j:=preserve.integrable_comp_of_integrable ((integrable_indicator_iff h).mpr i)
  have e:(U.indicator f ∘ coordinates)=ᵐ[B.μ.prod B.μ] f ∘ coordinates:=by
    rw [μ,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (B.measurable.prod B.measurable)] with z hz
    exact indicator_of_mem (show coordinates z∈U from ⟨B.midpoint hz.1 hz.2,mem_univ _⟩) _
  have v:B.μ.prod B.μ≤(volume:Measure S).prod volume:=by rw [μ,Measure.prod_restrict];exact Measure.restrict_le_self
  refine ⟨(j.mono_measure v).congr e,?_⟩
  change (∫ z,(f ∘ coordinates) z ∂B.μ.prod B.μ)≤_
  rw [←integral_congr_ae e]
  refine (integral_mono_measure v (ae_of_all _ fun _=>indicator_nonneg (fun z _=>n z) _) j).trans_eq ?_
  have t:=integral_map preserve.measurable.aemeasurable (g.aestronglyMeasurable
    (μ:=Measure.map coordinates (volume.prod volume)))
  rw [preserve.map_eq,integral_indicator h] at t
  rw [μ,Measure.restrict_prod_eq_prod_univ]
  exact t.symm
end Region


end UV.LocalNormal
