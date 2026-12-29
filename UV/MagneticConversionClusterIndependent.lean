import UV.MagneticConversionClusterCut

/-! Exact equality of the cut law and the corresponding pieces of two independent copies. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.MarkedPhoton

theorem split_law {A:Cov ι} (a:Corr A) (s:ι→Bool):
    ((law A).prod (law A)).map (mix s)=law (cut s A):=by
  have m:Measurable (mix s):=(mix_cont _).measurable
  letI:IsProbabilityMeasure (((law A).prod (law A)).map (mix s)):=
    Measure.isProbabilityMeasure_map m.aemeasurable
  rw [law_exact (a.cut s).pos]
  apply gaussian_projection_law_eq
  intro t
  have k:photonCharacteristic (((law A).prod (law A)).map (mix s)) t=
      photonCharacteristic (law A) (part s true t)*photonCharacteristic (law A) (part s false t):=by
    unfold photonCharacteristic
    rw [integral_map m.aemeasurable (by fun_prop),←integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [mix,dotProduct_add,part_dot,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [k,law_characteristic a.pos,law_characteristic a.pos,←Complex.exp_add,cut_quad,Complex.ofReal_add]
  congr 1
  ring

theorem split_expected {A:Cov ι} (a:Corr A) (s:ι→Bool) (f g:Sample ι→ℂ)
    (m:Measurable fun x=>f x*g x)
    (u:∀ x y,f (mix s (x,y))=f x) (v:∀ x y,g (mix s (x,y))=g y):
    (∫ x,f x*g x ∂law (cut s A))=(∫ x,f x ∂law A)*(∫ x,g x ∂law A):=by
  rw [←split_law a,integral_map (mix_cont s).measurable.aemeasurable m.aestronglyMeasurable,
    ←integral_prod_mul]
  exact integral_congr_ae (Eventually.of_forall fun z=>congrArg₂ (·*·) (u z.1 z.2) (v z.1 z.2))


end Cluster
end UV.Conversion
