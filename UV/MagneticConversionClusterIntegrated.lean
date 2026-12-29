import UV.MagneticConversionClusterFourier

/-! Joint absolute integration over slab times, all independent spatial momenta and every relative normal center, before Fubini. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial
namespace Layout
variable {b:ℕ} (G:Layout b) (P:Depth) (F:Field)
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] {μ:Measure E} [μ.IsAddHaarMeasure]
variable {T:Type} [MeasurableSpace T] {ν:Measure T} [IsFiniteMeasure ν]

def all (A:E→ₗ[ℝ](G.Inc→S)) (p:G.Inc→S) (t:T→G.Times)
    (y:(T × E) × G.Centers):ℂ:=G.integrand P F (t y.1.1) (A y.1.2+p) y.2

def coefficient (A:E→ₗ[ℝ](G.Inc→S)) (p:G.Inc→S) (t:T→G.Times)
    (y:T × E):ℂ:=G.spatial P F (t y.1) (A y.2+p)

theorem joint (A:E→ₗ[ℝ](G.Inc→S)) (a:Function.Injective A) (p:G.Inc→S)
    (t:T→G.Times) (m:Measurable t):
    Integrable (G.all P F A p t) ((ν.prod μ).prod volume):=by
  let n:=Module.finrank ℝ E+1
  have v:Integrable (fun x:E=>weight n ‖x‖) μ:=w_integrable (Nat.lt_succ_self _)
  obtain ⟨K,k,h⟩:=G.price P F n
  obtain ⟨C,c,r⟩:=affine_majorant A a p n
  have q:Measurable (G.all P F A p t):=by
    have u:Measurable (fun z:(T × E) × G.Centers=>A z.1.2+p):=
      (A.continuous_of_finiteDimensional.measurable.comp
        (measurable_snd.comp measurable_fst)).add measurable_const
    exact G.integrand_m P F (m.comp (measurable_fst.comp measurable_fst)) u measurable_snd
  have w:Integrable (fun _=>K*C) ν:=integrable_const _
  apply ((w.mul_prod v).mul_prod G.shapes_i).mono' q.aestronglyMeasurable
  filter_upwards with y
  refine (h _ _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (G.shapes_pos _)
  rw [mul_assoc K]
  exact mul_le_mul_of_nonneg_left (r y.1.2) k

theorem absolute (A:E→ₗ[ℝ](G.Inc→S)) (a:Function.Injective A) (p:G.Inc→S)
    (t:T→G.Times) (m:Measurable t):
    Integrable (G.coefficient P F A p t) (ν.prod μ):=by
  refine (G.joint P F A a p t m (ν:=ν) (μ:=μ)).integral_prod_left.congr ?_
  filter_upwards with y
  exact G.fourier P F (t y.1) (A y.2+p)

end Layout
end Cluster
end UV.Conversion
