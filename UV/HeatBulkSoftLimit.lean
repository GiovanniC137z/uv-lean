import UV.HeatBulkLongitudinal
import UV.HeatBulkLimitExp

/-! The thermodynamic soft bound. The mass and heat depth determine the three constants before the charge, the sequence of radii, the subsequence or the limiting law are chosen. -/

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
namespace Model
variable (M:Model) (B:Box)
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000
variable {D:Law} (Y:State D Tests) (t:ℕ→Box)

def Accumulates (M:Model):Prop:=∀ u:ℕ→ℝ,Tendsto u atTop atTop→
  ∃ s:ℕ→ℕ,StrictMono s ∧ ∃ t:ℕ→Box,(∀ i,(t i).R=u (s i)) ∧ Large t ∧
    ∃ P:Law,∃ Y:State P Tests,M.tends Y t

theorem accumulates:M.Accumulates:=by
  intro u h
  obtain ⟨j,b⟩:=eventually_atTop.mp (h.eventually (eventually_ge_atTop 1))
  let t:ℕ→Box:=fun n=>⟨u (j+n),b _ (Nat.le_add_right ..)⟩
  have r:StrictMono (fun i:ℕ=>j+i):=fun _ _ e=>Nat.add_lt_add_left e j
  have l:Large t:=h.comp r.tendsto_atTop
  obtain ⟨s,d,p⟩:=M.subsequence t l
  exact ⟨_,r.comp d,t ∘ s,fun _=>rfl,(show Tendsto _ _ _ from l).comp d.tendsto_atTop,p⟩

def AllLimits (M:Model):Prop:=∀ P:Law,∀ Z:State P Tests,M.limitLaw Z →
  ∃ K,M.Describes Z K ∧
    ∀ᵐ p:V ∂volume,p≠0 ∧ (∀ v,K p p v=0 ∧ K p v p=0) ∧
    (∀ v,symbol M.a M.δ true p*‖plane p v‖^2≤K p v v ∧
        K p v v≤symbol M.a M.δ false p*‖plane p v‖^2) ∧
    (‖p‖<M.r→∀ v:V,⟪p,v⟫=0→K p v v≤(1-M.c*M.e^2)*‖v‖^2/‖p‖^2)

theorem all_limits:M.AllLimits:=by
  intro D Y l
  obtain ⟨K,h⟩:=M.describe Y l
  refine ⟨K,h,?_⟩
  filter_upwards [h.matrix.full] with p e
  exact ⟨e.1,fun v=>e.2.kills v (h.matrix.linear p),fun v=>Bounds.anisotropic M v e.2,
    fun r v=>e.2.shortage r v⟩

theorem soft_limit {a m:ℝ} (ha:0<a) (hm:0<m):
    ∃ r c ε:ℝ,0<r ∧ 0<c ∧ 0<ε ∧ ∀ e:ℝ,|e|<ε →
      ∃ h:Regime a hm e r c,
        let L:Model:=⟨a,m,e,ha,hm,r,c,h⟩
        L.Accumulates ∧ L.AllLimits:=by
  obtain ⟨r,c,ε,p,d,b,y⟩:=window ha hm
  exact ⟨r,c,ε,p,d,b,fun e f=>⟨y e f,accumulates _,all_limits _⟩⟩

end Model
end Volume
end UV.HeatBulk
