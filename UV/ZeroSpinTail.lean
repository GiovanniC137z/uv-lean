import UV.ZeroSpinShift

/-! The same sixth-order estimate controls every shifted spin
column. It is applied after moving the winding character onto the
UV.RelativeSoft.Chord.incoming Fourier vector, so no derivative of the twist is needed. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.FurtherCurvatureShell

variable (D : ChordFrame) (a : OSFourSpace) (b : Background) (e : ℝ)

def hopScale (e : ℝ) (b : Background) := scale b ‖e‖ ^ 15

def columnCost (j : Fin 4) := ∑ i, cost 0 i j

def spinCostOf (v : Fin 4 → ℂ) := ∑ j, ‖v j‖ * columnCost j

theorem spinCostOf_nonneg (v : Fin 4 → ℂ) : 0 ≤ spinCostOf v :=
  Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg
    fun i _ => cost_pos 0 i j)

theorem shifted_entry_norm (k : TorusMode) (i j : Fin 4) :
    ‖project D (twistedHop D a b.hs.1 e b.ha.continuous (spinBasis D 4 (j,k))) i‖ ≤
      budget b 0 ‖e‖ i j (D.mom k+a) := by
  suffices ‖project D (twistedHop D a b.hs.1 e b.ha.continuous (spinBasis D 4 (j,k))) i‖ ≤
      budget b 0 ‖e‖ i j (D.mom k+a) * ‖UV.RelativeSoft.Chord.incoming D k‖ by
    rwa [(incoming_unit D).norm_eq_one,mul_one] at this
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [shifted_column D a b.hs.1 e b.ha.continuous k i j,
    cellMode_coe D.basis (D.mom k)] with x hx hy
  rw [hx,UV.RelativeSoft.Chord.incoming,hy,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (bound b 0 i j ‖e‖ e le_rfl x _) (norm_nonneg _)

theorem shifted_basis_norm (k : TorusMode) (j : Fin 4) :
    ‖twistedHop D a b.hs.1 e b.ha.continuous (spinBasis D 4 (j,k))‖ ≤
      columnCost j * hopScale e b * normalPacketWeight (D.mom k+a) := by
  apply (norm_fiber D _).trans
  simp only [columnCost,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => shifted_entry_norm D a b e k i j

theorem shifted_spin_norm (k : TorusMode) (v : Fin 4 → ℂ) :
    ‖twistedHop D a b.hs.1 e b.ha.continuous (vector (spinBasis D 4) k v)‖ ≤
      spinCostOf v * hopScale e b * normalPacketWeight (D.mom k+a) := by
  rw [vector,map_sum]
  apply (norm_sum_le ..).trans
  simp only [spinCostOf,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_smul,norm_smul,mul_assoc ‖v j‖,mul_assoc ‖v j‖]
  exact mul_le_mul_of_nonneg_left (shifted_basis_norm D a b e k j) (norm_nonneg _)

def deltaHop :=
  twistedHop D a b.hs.1 e b.ha.continuous - twistedHop D a b.hs.1 0 b.ha.continuous

theorem delta_norm (k : TorusMode) (v : Fin 4 → ℂ) :
    ‖deltaHop D a b e (vector (spinBasis D 4) k v)‖ ≤
      spinCostOf v * (hopScale e b + hopScale 0 b) * normalPacketWeight (D.mom k+a) := by
  rw [deltaHop,ContinuousLinearMap.sub_apply,mul_add,add_mul]
  exact (norm_sub_le ..).trans (add_le_add
    (shifted_spin_norm D a b e k v) (shifted_spin_norm D a b 0 k v))

end UV.RelativeSpectrum