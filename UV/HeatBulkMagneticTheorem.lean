import UV.HeatBulkMagneticTransfer
import UV.HeatBulkSoftLimit

/-! Bulk photon laws and a magnetic obstruction at fixed weak charge. For each allowed nonzero real charge one spatial curl works for every limiting law of the exact heat-link determinant. -/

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
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)

/-- The detector, annulus and moment are chosen before the volume sequence or the limit.
The comparison uses all time windows supported away from the static mode. -/
def Obstruction (M:Model):Prop:=∃ A:Annulus M,∀ D:Law,∀ Y:State D Tests,
  M.limitLaw Y →
    (∀ ρ:Measure ℝ,¬Represents Y A.g ρ) ∧
    (∀ μ:Measure ℝ,∀ w:ℝ≥0∞,¬Transfer Y A.g μ w) ∧
    ∃ K,M.Describes Y K ∧ A.Control (frequency K A.g) ∧
      (∀ u:Window ℝ,Integrable (traceAt u (signal K A.g)) ∧
        measured Y u A.g=∫ q,traceAt u (signal K A.g) q) ∧
      ∀ ρ:Measure ℝ,¬RepresentsAE (frequency K A.g) ρ

theorem obstruction (M:Model) (e:M.e≠0):Obstruction M:=by
  obtain ⟨A⟩:=annulus M e
  refine ⟨A,fun D Y l=>?_⟩
  obtain ⟨K,h⟩:=M.describe Y l
  exact ⟨fun _=>A.no_weak Y h,A.no_transfer Y h,K,h,A.interval h.matrix,
    fun u=>measurement u A.g h,fun _=>A.no_ae Y h⟩

/-- Current manuscript, theorem `thm:bulk-magnetic-uv`. -/
theorem bulk_magnetic_uv {a m:ℝ} (ha:0<a) (hm:0<m):
    ∃ r c ε:ℝ,0<r ∧ 0<c ∧ 0<ε ∧ ∀ e:ℝ,|e|<ε →
      ∃ h:Regime a hm e r c,
        let L:Model:=⟨a,m,e,ha,hm,r,c,h⟩
        L.Accumulates ∧ L.AllLimits ∧ (e≠0→Obstruction L):=by
  obtain ⟨r,c,ε,p,d,t,l⟩:=Model.soft_limit ha hm
  refine ⟨r,c,ε,p,d,t,fun e b=>?_⟩
  obtain ⟨h,z,w⟩:=l e b
  exact ⟨h,z,w,obstruction ⟨a,m,e,ha,hm,r,c,h⟩⟩

end Magnetic
end Volume
end UV.HeatBulk
