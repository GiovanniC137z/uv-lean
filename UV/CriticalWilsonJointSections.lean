import UV.CriticalWilsonJointTable
import UV.CriticalWilsonJointResponse
import UV.CriticalWilsonGraphSeries

/-! At fixed depth the two finite sections can tend to infinity independently. First take a pathwise limit of charge derivatives, then average against a possibly correlated Maxwell insertion. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Chords

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RelativeSoft.FlatPhoton
open UV.NextCurvatureLaw UV.HeatLinkMaxwell UV.HeatLinkGround UV.CellSpectrum UV.WilsonCharge
open UV.ChargeGrowth UV.HeatLinkDeterminant
open scoped NNReal Classical
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
open UV.MarkedRoot.OrderedAction UV.CurvatureWick UV.ResumeCurvatureSmooth
open UV.FurtherCurvatureShell UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
local notation "μ" => commonGaussian 4
open UV.BoundedHop UV.ResumeCurvatureDistributions Matrix
open UV.HeatLinkMarks.ElectricOrders
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable (t : DepthPoint) {J : Sample → ℂ}

variable {A : Type} {L : Filter A}
    {q : A → Finset WholeIndex} {p : A → Finset MeanZeroMode}

theorem simultaneous_sections [L.IsCountablyGenerated] [NeBot L]
    (hq : Tendsto q L atTop) (hp : Tendsto p L atTop) (n : ℕ) (X : Sample) (e : ℝ) :
    Tendsto (fun i => iteratedDeriv n (B.boxSource v w t (q i) (truncate (p i) X)) e)
      L (𝓝 (iteratedDeriv n (B.rawSource v w t X) e)) := by
  let G i := B.held t (truncate (p i) X)
  let F := B.held t X
  have he : B.rawSource v w t X = restoredHS ∘ jointTable B.D (B.pos t) F v w B.m :=
    (funext (joint_table_value B.D (B.pos t) F (B.smooth t X) (B.per t X) B.hm v w)).symm
  rw [he]
  exact Simultaneous.response_limit ((border_exhausts (Fin l)).comp hq)
    (fun i => joint_table_smooth B.D (B.pos t) (G i) v w B.m)
    (joint_table_smooth B.D (B.pos t) F v w B.m) e n
    (fun k => Simultaneous.bordered_truncation G F (fun i => B.held_shrink t (p i) X)
      (fun x => (B.held_limit t X x).comp hp) B.D (B.pos t) v w B.m k e)

theorem simultaneous_mean [L.IsCountablyGenerated] [NeBot L] (h : Insert J)
    (hq : Tendsto q L atTop) (hp : Tendsto p L atTop) (n : ℕ) :
    Tendsto (fun i => B.boxMean v w t J n (q i) (truncate (p i))) L
      (𝓝 (response (B.avg v w J t) n)) := by
  have g := B.mean_limit v w t h n (q:=q) (r:=fun i => truncate (p i))
    (fun i => truncate_meas _) (fun i => B.held_shrink t (p i))
    (u:=fun X => response (B.rawSource v w t X) n)
    (fun X => (B.simultaneous_sections v w t hq hp n X 0).div_const _)
  simp only [response,div_mul_eq_mul_div,integral_div] at g
  rw [response,(B.avg_orders v w h t).2]
  exact g

end UV.CriticalWilson.Chords
