import UV.ZeroCellBasis
import UV.ChordFinishRapid

/-! The actual heat-link hopping column on the original position space.
Here no unmarked hop is subtracted, no free inverse is inserted, and
the width is an arbitrary positive real. -/

noncomputable section
open MeasureTheory Set Real UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks UV.FurtherCurvatureShell
open scoped ContDiff Matrix.Norms.L2Operator
namespace UV.CellSpectrum

open private phase_entry_integrable unfold_wave from UV.RelativeChordLiftedColumn

variable (D : ChordFrame) {σ : ℝ} (hs : 0 < σ) (e : ℝ)
  {A : OSFourSpace → OSFourSpace} (ha : Continuous A) (i j : Fin 4)
include hs ha

theorem scalar_unfold (x : OSFourSpace) (k : TorusMode) :
    (∫ y, endpointSpin D.basis σ e A x y (i,j) *
        normalizedWave D.basis (D.mom k) y ∂cellVolume D.basis) =
      normalizedWave D.basis (D.mom k) x *
        ∫ z, phase (D.mom k) z * liftedEntry σ e A x z i j := by
  let F := fun z => liftedEntry σ e A x z i j
  have he (y) : endpointSpin D.basis σ e A x y (i,j) =
      ∑' w : NormalReciprocalLattice D.basis, F ((w:OSFourSpace)+(y-x)) :=
    (endpoint_entry_limit D.basis hs e A x y i j).tsum_eq.symm
  simp_rw [he, mul_comm _ (normalizedWave D.basis (D.mom k) _)]
  exact unfold_wave D x k F (phase_entry_integrable hs e ha x _ i j)

def scalarKernel : SlabKernel.Bounded OSFourSpace where
  val x y := endpointSpin D.basis σ e A x y (i,j)
  measurable := endpoint_entry_measurable _ hs e ha i j
  bound := (endpoint_entry_bound D.basis hs).choose
  nonneg := (endpoint_entry_bound D.basis hs).choose_spec.1
  bounded x y := (endpoint_entry_bound D.basis hs).choose_spec.2 e A x y i j

def scalarHop : Cell D →L[ℂ] Cell D :=
  SlabKernel.operator (cellVolume D.basis) (scalarKernel D hs e ha i j)

theorem column_read (k : TorusMode) :
    ∀ᵐ x ∂cellVolume D.basis, scalarHop D hs e ha i j (cellBasis D k) x =
      normalizedWave D.basis (D.mom k) x *
        ∫ z, phase (D.mom k) z * liftedEntry σ e A x z i j := by
  rw [basis_vector]
  filter_upwards [SlabKernel.operator_coe (cellVolume D.basis) (scalarKernel D hs e ha i j)
    (incoming D k)] with x hx
  rw [scalarHop, hx, ← scalar_unfold D hs e ha i j]
  apply integral_congr_ae
  filter_upwards [cellMode_coe D.basis (D.mom k)] with y hy
  exact congrArg (fun z => (scalarKernel D hs e ha i j).val x y * z) hy

omit ha in
theorem column_rapid (hA : ContDiff ℝ ∞ A) (hp : LatticePeriodic D.basis A) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : TorusMode,
      ‖scalarHop D hs e hA.continuous i j (cellBasis D k)‖ ≤ C * ((1 + ‖D.mom k‖) ^ n)⁻¹ := by
  obtain ⟨C,hC,H⟩ := Chord.rapid n hs hA hp e i j
  refine ⟨C,hC,fun k => ?_⟩
  have hv : ‖incoming D k‖ = 1 := (relative_chord_box_orthonormal D).norm_eq_one k
  suffices ‖scalarHop D hs e hA.continuous i j (cellBasis D k)‖ ≤
      C * ((1 + ‖D.mom k‖) ^ n)⁻¹ * ‖incoming D k‖ by rwa [hv,mul_one] at this
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [column_read D hs e hA.continuous i j k,
    cellMode_coe D.basis (D.mom k)] with x hx hy
  rw [hx, incoming, hy, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (H x _) (norm_nonneg _)

omit ha in
theorem summable_hop (hA : ContDiff ℝ ∞ A) (hp : LatticePeriodic D.basis A) :
    Summable (fun k => ‖scalarHop D hs e hA.continuous i j (cellBasis D k)‖) := by
  obtain ⟨C,_,H⟩ := column_rapid D hs e i j hA hp 6
  exact ( (Chord.packet_sum D).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) H

end UV.CellSpectrum
