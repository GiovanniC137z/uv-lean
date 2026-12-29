import UV.PhotonLimitCutRows

/-! A pair of switched directed kernels on the large slab has exactly the determinant of the original shorter slab. Equality uses source support and the full nuclear operator, including cross terms. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open UV.OpticalMoment UV.SectorPlane
open AllStrength Magnetic SlabKernel
open scoped ComplexInnerProductSpace
variable {X:Type} [MeasurableSpace X] {μ ν:Measure X}


theorem compress_source {H G:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A:Terms H) (L:H→L[ℂ] G) (R:G→L[ℂ] H)
    (h:∀ x,A.op (R (L x))=A.op x):(compress A L R).det=A.det:=by
  let idH:=ContinuousLinearMap.id ℂ H
  rw [compress_det,show R.comp L=(R.comp L).comp idH from rfl,
    ←compress_det]
  apply Terms.ext_det
  exact ContinuousLinearMap.ext (fun x=>(compress_op ..).trans (h x))

variable {W:Window μ ν} {p:Phase X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Window.compressed {U V A B:Bounded X} (a:W.Directed p U A)
    (b:W.Directed p V B) (F:Terms (Lp ℂ 2 ν)) (G:Terms (Lp ℂ 2 μ))
    (l:F.op=operator ν U*operator ν V)
    (r:G.op=operator μ A*operator μ B):F.det=G.det:=by
  have h (v:Lp ℂ 2 ν):F.op (W.leave p (W.enter p v))=F.op v:=by
    rw [l,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,b.factors]
  rw [←compress_source F _ _ h]
  apply Terms.ext_det
  ext1 x
  rw [compress_op,l,r,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    a.restrict,b.restrict,W.retract]


end UV.PhotonLimit
