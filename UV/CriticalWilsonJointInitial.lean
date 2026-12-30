import UV.CriticalWilsonJointScale
import UV.CriticalWilsonJointFree

/-! A width-dependent bound on the unmarked spin matrix, uniform over all probe and photon sections. -/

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

open Simultaneous
open scoped Matrix.Norms.Frobenius

theorem initial_matrix_bound (l : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : DepthPoint) (X : Sample) (q : Finset WholeIndex),
      ‖block q (B.initial t X) (Fin l)‖ ≤ K/(B.σ t)^3 := by
  obtain ⟨C,hC,ht⟩ := spin_budget B.D B.m
  let L := padKernel WholeIndex (Fin l)
  refine ⟨‖L‖ * C 0, mul_nonneg (norm_nonneg _) (hC _),fun r X q => ?_⟩
  apply (hs_section_norm (borderSet (Fin l) q) (L (B.initial r X))).trans
  apply (L.le_opNorm _).trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
  have h := ht (B.pos r) (B.small r) (B.held r X) 0
  rw [pow_zero,mul_one] at h
  exact (norm_snd_le _).trans h

def rowData (i : Fin l) := (spinBasis B.D 4).repr (v i)
def columnData (i : Fin l) := (spinBasis B.D 4).repr ((B.m:ℂ)⁻¹ • w i)

def borderPrice := overhead ‖probeBorder (B.rowData v) (B.columnData w)‖

theorem borderPrice_pos : 0 < B.borderPrice v w := exp_pos _

end UV.CriticalWilson.Chords
