import UV.CriticalWilsonAverage
import UV.ZeroWindowSource

/-! A common deterministic bound for a full photon sample and all its transverse Fourier compressions at the same depth. The charged width can differ from the harmonic length. -/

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

def held (X:Sample):UV.BoundedHop.Field where
  A:=B.A t X
  ha:=(B.smooth t X).continuous
  M:=chartCost B.D B.s * FlatPhoton.size t X
  hm:=zero_le_one.trans (one_le_mul_of_one_le_of_one_le (chartCost_one _ _) (size_one _ _))
  hb x:=by
    simpa only [norm_iteratedFDeriv_zero] using
      chart_control B.D B.s t X 0 (by decide) (pull B.D x)

theorem held_one (X:Sample):1≤(B.held t X).M:=
  one_le_mul_of_one_le_of_one_le (chartCost_one _ _) (size_one _ _)

theorem held_shrink (S:Finset MeanZeroMode) (X:Sample):
    (B.held t (truncate S X)).M≤(B.held t X).M:=by
  have h:=t.property.1
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (truncate_size S X)
    (by positivity)) (zero_le_one.trans (chartCost_one _ _))

theorem held_moments {J:Sample→ℂ} (h:Insert J) (n:ℕ):
    Integrable (fun X=>(B.held t X).M^n * ‖J X‖) μ:=by
  simp only [held,FlatPhoton.size,←mul_assoc,mul_pow]
  simp only [mul_assoc]
  exact (((initial_budget.weight h n).1.const_mul _).const_mul _)

theorem read_trunc (S:Finset MeanZeroMode) (X:Sample) (u:UnitVector V) (k:MeanZeroMode):
    FlatPhoton.read B.D t.val u (truncate S X) k=
      if k∈S then FlatPhoton.read B.D t.val u X k else 0:=by
  simp only [FlatPhoton.read,truncate_regular]
  by_cases hk : k∈S <;> simp [FlatPhoton.raw,compressedGaussianPhoton,truncate,slot,hk]

open scoped RealInnerProductSpace

theorem held_sum (S:Finset MeanZeroMode) (X:Sample) (x:V) (i:Fin 4):
    B.A t (truncate S X) x i=∑ k∈S,FlatPhoton.read B.D t.val (osAxis i) X k *
      (B.s*wave k ⟪B.D.mom k,x⟫):=by
  rw [A,←(field_series B.D t.property.1 B.s i (truncate S X) x).tsum_eq]
  rw [tsum_eq_sum (s:=S) (fun k hk=>by rw [B.read_trunc,if_neg hk,zero_mul])]
  exact Finset.sum_congr rfl fun k hk=>by rw [B.read_trunc,if_pos hk]

theorem held_limit (X:Sample) (x:V):
    Tendsto (fun S=>(B.held t (truncate S X)).A x) atTop (𝓝 ((B.held t X).A x)):=by
  apply (PiLp.continuous_toLp 2 (fun _:Fin 4=>ℝ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun S=>B.A t (truncate S X) x i) _ (𝓝 (B.A t X x i))
  simp_rw [B.held_sum]
  exact field_series B.D t.property.1 B.s i X x

end Chords
end UV.CriticalWilson
