import UV.CriticalWilsonGraphPacket
import UV.CriticalWilsonOrdinary

/-! Convergence and exact identification with the Taylor jet. Both unrestricted Fourier limits are taken inside the radial integral. The origin coefficients exist even at orders for which no ordinary derivative is asserted. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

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
namespace Chords
variable (B:Chords) {l:ℕ} (v w:Fin l→SpinSpace B.D.basis)

variable {J:Sample→ℂ} (h:Fourier B.D J)

def diagram (t:DepthPoint) (n:ℕ) (q:Finset TorusMode) (S:Finset MeanZeroMode):=
  freeScalar B.D q B.m (B.σ t) *
    contraction (covariance B.D) (B.marked_words v w t n q S h).choose

def series (t:DepthPoint) (n:ℕ):=
  limUnder atTop (fun q=>limUnder atTop (B.diagram v w h t n q))

def bare (G:Ground) (n:ℕ):=∫ t:DepthPoint,G.rho t • B.series v w h t n

theorem transverse_graphs (t:DepthPoint) (n:ℕ) (q:Finset TorusMode):
    Tendsto (B.diagram v w h t n q) atTop
      (𝓝 (B.boxMean v w t J n (spinBox q) id)):=by
  apply ((B.transverse v w t h.insert n (spinBox q)).comp symmetric_cofinal).congr'
  exact .of_forall fun S=>(B.graph_equals v w t n q S (J:=J) _
    (B.marked_words v w t n q S h).choose_spec).symm

theorem charged_graphs (t:DepthPoint) (n:ℕ):
    Tendsto (fun q=>limUnder atTop (B.diagram v w h t n q)) atTop
      (𝓝 (response (B.avg v w J t) n)):=by
  simp_rw [fun q=>(B.transverse_graphs v w h t n q).limUnder_eq]
  exact (B.charged v w t h.insert n).comp spin_exhaust

variable (G:Ground) (a:B.Admitted G)

theorem radial_graphs (t:DepthPoint) (n:ℕ):
    G.rho t • B.series v w h t n =
      (n.factorial:ℝ)⁻¹ • iteratedDeriv n (B.radial v w G J t) 0:=by
  rw [series,(B.charged_graphs v w h t n).limUnder_eq]
  change _ = _ • iteratedDeriv n (G.rho t • B.avg v w J t) 0
  rw [iteratedDeriv_const_smul ((contDiff_infty.mp (B.avg_orders v w h.insert t).1 n).contDiffAt)
    (G.rho t),smul_comm (n.factorial:ℝ)⁻¹]
  exact congrArg (G.rho t • ·) (response_match n _ rfl)

include a

theorem bare_integrable (n:ℕ):
    Integrable (fun t=>G.rho t • B.series v w h t n) (volume:Measure DepthPoint):=by
  simp_rw [B.radial_graphs v w h G]
  exact (B.origin_absolute v w G h.insert a n).2.1.fun_smul _

theorem bare_series : B.jet v w G J=B.bare v w h G:=by
  funext n
  rw [jet,←(B.origin_absolute v w G h.insert a n).2.2,derivative,bare]
  simp_rw [B.radial_graphs v w h G]
  rw [integral_smul]

theorem divided_series :
    B.quotientJet v w G J = divideSeries (B.bare v w h G)
      (B.bare (l:=0) Fin.elim0 Fin.elim0 (fixed_one B.D 1) G):=by
  rw [quotientJet,vjet,B.bare_series v w h G a,B.bare_series (l:=0) Fin.elim0 Fin.elim0
    (fixed_one B.D 1) G a]

end Chords
end UV.CriticalWilson
