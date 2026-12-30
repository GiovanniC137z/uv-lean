import UV.CriticalWilsonJointReadout

/-! The approximants use a common external mode set and a common finite power set throughout the mixed shift and linear probe calculation. Each factor is evaluated on the same Maxwell field. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.JointSource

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
open UV.ResumeCurvatureRawBounds UV.ContinueCurvatureGaussian UV.HeatLinkProbe
local notation "Slot" => ModeSlot 4

variable {D : ChordFrame} {J K : Sample → ℂ}

theorem approx_const (D : ChordFrame) (c : ℂ) : Approx D (fun _ => c) :=
  ⟨fun _ _ => c,_,fun _ => fixed_one D c,Moment.const (norm_nonneg _),
    fun _ _ => le_rfl,fun _ => tendsto_const_nhds⟩

theorem Approx.add (h : Approx D J) (g : Approx D K) : Approx D (fun X => J X + K X) := by
  obtain ⟨P,U,f,u,b,k⟩ := h
  obtain ⟨Q,T,r,t,a,d⟩ := g
  exact ⟨fun i X => P i X+Q i X,_,fun i => (f i).add (r i),u.add t,
    fun i X => (norm_add_le ..).trans (add_le_add (b i X) (a i X)),fun X => (k X).add (d X)⟩

theorem Approx.mul (h : Approx D J) (g : Approx D K) : Approx D (fun X => J X * K X) := by
  obtain ⟨P,U,f,u,b,k⟩ := h
  obtain ⟨Q,T,r,t,a,d⟩ := g
  refine ⟨fun i X => P i X*Q i X,_,fun i => (f i).mul (r i),u.mul t,
    fun i X => ?_,fun X => (k X).mul (d X)⟩
  rw [norm_mul]
  exact mul_le_mul (b i X) (a i X) (norm_nonneg _) (u.nn X)

variable {I : Type} [Fintype I] {W : (I → ℝ) → Sample → ℂ}

theorem approx_variation (h : Variation (Readout D) W) (x : I → ℝ) :
    Approx D (W x) := by
  induction h with
  | scalar _ _ => exact approx_const D _
  | read _ _ z => exact approximate_read z
  | tilt _ _ _ _ _ a => exact approximate_tilt a _
  | add _ _ l r => exact l.add r
  | mul _ _ l r => exact l.mul r

open Modes in
theorem approx_mixed (P : Modes.Input D I) (L : List (I → ℝ)) (x : I → ℝ) :
    Approx D (varyMany L P.family.change x) := by
  have d : P.family.carries (Readout D) := by
    intro i
    refine ⟨?_,P.probe i,P.pr i,rfl⟩
    exact ⟨dual D (P.shift i),(P.sr i).dual_ok,congrArg linear (P.tr i).lift_current⟩
  exact approx_variation ((P.family.variation d).many L) x

end UV.CriticalWilson.JointSource
