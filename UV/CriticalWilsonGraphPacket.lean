import UV.CriticalWilsonCharacters
import UV.CriticalWilsonWickProbes
import UV.CriticalWilsonGraphMean
import UV.ZeroSpinBox
import UV.ZeroWickPacket

/-! Actual signed loop and open-chain packets with the full contact assignment at each visit. The graph value is independent of the choice of polynomial expansion into Wick words. -/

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
variable (t:DepthPoint)
open UV.HeatLinkMarks.ElectricOrders
variable (n:ℕ) (q:Finset TorusMode) (S:Finset MeanZeroMode) {J:Sample→ℂ}

def paths (X:Sample):=packet B.m (B.σ t) (carriers B.D q)
  (axisOf S) (B.physical S) (B.weight t S X)
  (spinBorderRows B.D q v) (columns B.D q w) n

theorem marked_words (j:Fourier B.D J):
    Expansion (photon B.D) (fun X=>B.paths v w t n q S X * J X):=by
  have h (i:Letter S):Expansion (photon B.D) (fun X=>B.weight t S X i):=by
    let c:ℂ:=((B.s*exp (-t.val*‖B.D.mom i.2.val‖):ℝ):ℂ)
    refine expansion_eq (expansion_mul (expansion_constant _ c)
      (expansion_slot (photon B.D) (i.2.val,axisOf S i))) (fun X hx=>?_)
    simp only [weight,c,HeatLinkMaxwell.sample,if_pos hx,photon]
  exact expansion_mul (expand_packet (a:=B.weight t S) h (B.σ t) (axisOf S)
    (B.physical S) (carriers B.D q) B.m (spinBorderRows B.D q v) (columns B.D q w) n) j.words

theorem compressed_paths (X:Sample):
    response (B.boxSource v w t (spinBox q) (truncate (symmetricModes S) X)) n=
      freeScalar B.D q B.m (B.σ t) * B.paths v w t n q S X:=
  spin_packet B.D q (B.pos t) (B.held t (truncate (symmetricModes S) X))
    (B.per t _) v w B.hm _ _ _ (B.characters t S X) n

theorem graph_equals (P:WickForm PhotonLeg) (h:∀ X∈regularSet,B.paths v w t n q S X*J X=
    HeatLinkMaxwell.value (photon B.D) P X):
    freeScalar B.D q B.m (B.σ t)*contraction (covariance B.D) P=
      B.boxMean v w t J n (spinBox q) (truncate (symmetricModes S)):=by
  rw [←(evaluate_form (f:=fun X=>B.paths v w t n q S X*J X) (photon_law B.D) P h).2,
    ←integral_const_mul,boxMean]
  simp only [compressed_paths,mul_assoc]

end Chords
end UV.CriticalWilson
