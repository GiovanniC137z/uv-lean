import UV.MagneticConversionClusterLayout
import UV.MagneticConversionClusterBlockMeasurable

/-! The Fourier transform in the relative centers of each normal block. All the absolute center integrals are finite, uniformly in the slab. -/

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

variable {α:Type} [MeasurableSpace α] {t:α→G.Times} {p:α→G.Inc→S} {x:α→G.Centers}

theorem integrand_m (a:Measurable t) (b:Measurable p) (c:Measurable x):
    Measurable (fun z=>G.integrand P F (t z) (p z) (x z)):=by
  let g:=fun i (z:α)=>(G.part i).kernel P F (t z i) (G.extract (p z) i) (x z i)
  have h (i):Measurable (g i):=by
    have u:Measurable (fun z=>G.extract (p z) i):=
      measurable_pi_iff.mpr fun j=>(measurable_pi_iff.mp b) ⟨i,j⟩
    exact (G.part i).kernel_m P F ((measurable_pi_iff.mp a) i) u ((measurable_pi_iff.mp c) i)
  exact Finset.measurable_fun_prod (f:=g) Finset.univ (fun i _=>h i)

theorem integrand_i (t:G.Times) (p:G.Inc→S):Integrable (G.integrand P F t p):=by
  obtain ⟨K,_,h⟩:=G.price P F 1
  have m:=G.integrand_m P F (t:=fun _=>t) (p:=fun _=>p)
    measurable_const measurable_const (measurable_id (α:=G.Centers))
  exact (G.shapes_i.const_mul _).mono' m.aestronglyMeasurable (Eventually.of_forall (h t p))

theorem fourier (t:G.Times) (p:G.Inc→S):
    (∫ x,G.integrand P F t p x)=G.spatial P F t p:=
  integral_fintype_prod_volume_eq_prod
    (fun i=>(G.part i).kernel P F (t i) (G.extract p i))

end Layout
end Cluster
end UV.Conversion
