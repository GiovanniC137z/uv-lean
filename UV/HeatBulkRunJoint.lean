import UV.HeatBulkRun
import UV.PhotonLimitClosed

/-! Closed linear subspace of simultaneously matched observables. Its first coordinate retains the unweighted Maxwell input for each actual box. -/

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
namespace Model.Run
variable {M:Model} {t:ℕ→Box} (G:M.Run t)
open scoped BoundedContinuousFunction
open BoundedContinuousFunction

abbrev Joint (Y:Law):=(ℕ→ᵇInput)×Y.H

def bond:Submodule ℝ (Joint G.P) where
  carrier:={u|G.chart.Match (fun n=>M.A (t n) (u.1 n)) u.2}
  zero_mem':=by
    change G.chart.Match (fun n=>M.A (t n) 0) 0
    simpa only [map_zero] using G.chart.basic 0
  add_mem':=by
    intro u v a b
    change G.chart.Match (fun n=>M.A (t n) (u.1 n+v.1 n)) (u.2+v.2)
    simp only [map_add]
    exact Chart.Match.add a b
  smul_mem':=by
    intro r u a
    change G.chart.Match (fun n=>M.A (t n) (r • u.1 n)) (r • u.2)
    simp only [map_smul]
    exact Chart.Match.smul a r

theorem capped {u v:Joint G.P} (n:ℕ):
    dist (M.A (t n) (u.1 n)) (M.A (t n) (v.1 n))≤slope (M.δ)*dist u v:=by
  refine ((M.cmp (t n)).dist (f:=M.A (t n)) M.small (u.1 n) (v.1 n)).trans
    (mul_le_mul_of_nonneg_left ?_ (slope_pos M.small).le)
  exact (dist_coe_le_dist n).trans (le_max_left ..)

theorem complete:IsClosed (G.bond:Set (Joint G.P)):=by
  apply IsSeqClosed.isClosed
  intro f z h L
  change G.chart.Match (fun n=>M.A (t n) (z.1 n)) z.2
  intro ε p
  have y:=slope_pos M.small
  obtain ⟨i,r⟩:=(L.eventually (Metric.ball_mem_nhds _ (by positivity : 0<ε/2/(1+slope (M.δ))))).exists
  have q₁:dist z (f i)*(1+slope (M.δ))<ε/2:=(lt_div_iff₀ (by positivity)).mp
    (by rw [dist_comm];exact r)
  have q₂:dist z (f i)≤ε/2:=by nlinarith [dist_nonneg (x:=z) (y:=f i)]
  have u:G.chart.Match (fun n=>M.A (t n) ((f i).1 n)) (f i).2:=h i
  obtain ⟨b,l,d⟩:=u (ε/2) (by linarith)
  refine ⟨b,fun n=>?_,?_⟩
  · exact (dist_triangle _ (M.A (t n) ((f i).1 n)) _).trans
      (by linarith [G.capped (u:=z) (v:=f i) n,l n,dist_nonneg (x:=z) (y:=f i)])
  have o:dist z.2 (f i).2≤dist z (f i):=le_max_right ..
  exact (dist_triangle _ (f i).2 _).trans (by linarith)

end Model.Run
end Volume
end UV.HeatBulk
