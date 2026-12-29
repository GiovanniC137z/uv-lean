import UV.HeatBulkRotationWeight

/-! Intertwining on square-summable Maxwell inputs. The complex characteristic functional and the entire real covariance use the same transformed density. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open scoped Classical
namespace Action
variable (A:Action)
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

open PhotonLimit
theorem spans:Tendsto span atTop atTop:=by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop s] with t h
  exact h.trans Finset.subset_union_left

theorem free (u v:Input) (b:∀ i,v i=A.adj.act u i):
    (whiteMap normalized_law v:Sample→ℝ)=ᵐ[commonGaussian 4]
      fun X=>whiteMap normalized_law u (A.act X):=by
  let T:Lp ℝ 2 (commonGaussian 4)→ₗᵢ[ℝ] Lp ℝ 2 (commonGaussian 4):=
    Lp.compMeasurePreservingₗᵢ ℝ A.act A.gaussian
  have l:T (whiteMap normalized_law u)=whiteMap normalized_law v:=by
    have h:=T.continuous.tendsto (isonormal normalized_law u)
    refine tendsto_nhds_unique (h.comp ((exhaust u).comp spans)) (((exhaust v).comp spans).congr ?_)
    intro s
    apply Lp.ext
    refine (partial_ae normalized_law v (span s)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving (sectionAt u (span s)) A.gaussian).symm
    filter_upwards [A.gaussian.quasiMeasurePreserving.ae (partial_ae normalized_law u (span s))] with X hX
    simp only [Function.comp_apply,sectionAt,hX,scale,duality,show (v:Sample)=A.adj.act u from funext b]
  rw [←l]
  exact Lp.coeFn_compMeasurePreserving _ _

variable (p:A.Preserves hr ha e m)
include p hR

theorem intertwine (u v:Input) (b:∀ i,v i=A.adj.act u i):
    photon hr hR ha m e v=Lp.compMeasurePreserving A.act (A.tilted hr hR ha e p)
      (photon hr hR ha m e u):=by
  let W:=density hr hR ha m e
  apply Lp.ext
  refine (W.test_ae _).trans (EventuallyEq.trans (W.ac.ae_le (A.free u v b)) ?_)
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm
  exact ((A.tilted hr hR ha e p).quasiMeasurePreserving.ae (W.test_ae (whiteMap normalized_law u))).mono
    fun _ h=>h.symm

theorem weyl (u v:Input) (b:∀ i,v i=A.adj.act u i):
    (density hr hR ha m e).law.weyl (photon hr hR ha m e v)=
    (density hr hR ha m e).law.weyl (photon hr hR ha m e u):=by
  rw [A.intertwine hr hR ha e p u v b]
  let f:=fun X=>Vacuum.character (photon hr hR ha m e u X)
  refine Eq.trans ?_ ((A.tilted hr hR ha e p).integral_comp A.embedding f)
  exact integral_congr_ae ((Lp.coeFn_compMeasurePreserving _ _).mono fun _ h=>congrArg _ h)

end Action
end Volume
end UV.HeatBulk
