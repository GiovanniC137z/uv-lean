import UV.ZeroHeatSmooth
import UV.ZeroHeatNuclear

/-! Every charge derivative is first summed over all winding lifts.
The normalized incoming character unfolds that very same derivative
on the cover, including the unmarked operator at n = 0. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft
open UV.RelativeSoft.Chord UV.FurtherCurvatureShell UV.BoundedHop
open scoped ComplexInnerProductSpace Matrix.Norms.L2Operator
namespace UV.CellSpectrum

open private unfold_wave from UV.RelativeChordLiftedColumn

variable (D : ChordFrame) {σ : ℝ} (hs : 0 < σ) (F : UV.BoundedHop.Field)
    (n : ℕ) (t : ℝ) (i j : Fin 4)

local notation "V" => OSFourSpace

set_option maxHeartbeats 1200000

include hs in
theorem marked_integrable (x q : V) :
    Integrable (fun z => phase q z * marked n σ t F.A x z i j) := by
  apply ((relative_chord_lift_mass (wider hs)).1.const_mul (F.M^n * liftCost σ n)).mono'
  · have hp : Continuous (phase q) := by unfold phase; fun_prop
    have hg : Continuous (fun z : V => (x,z)) := continuous_const.prodMk continuous_id
    have hc := Continuous.comp (mark_continuous F n σ t i j) hg
    exact (hp.mul hc).aestronglyMeasurable
  · apply ae_of_all
    intro z
    rw [norm_mul,phase_norm,one_mul]
    exact mark_estimate hs F.hm F.hb n t x z i j

def markedKernel : SlabKernel.Bounded V where
  val x y := entry D.basis F n σ t x y i j
  measurable := entry_measurable D.basis hs F n t i j
  bound := F.M^n * cost D.basis hs n
  nonneg := mul_nonneg (pow_nonneg F.hm _) (cost_nonneg D.basis hs n)
  bounded x y := (entry_budget D.basis hs F n t x y i j).2

def markedCell (k : TorusMode) :=
  SlabKernel.operator (cellVolume D.basis) (markedKernel D hs F n t i j) (cellBasis D k)

theorem marked_cell_read (k : TorusMode) :
    ∀ᵐ x ∂cellVolume D.basis, markedCell D hs F n t i j k x =
      normalizedWave D.basis (D.mom k) x * fourierMark n σ t F.A x (D.mom k) i j := by
  rw [markedCell,basis_vector]
  filter_upwards [SlabKernel.operator_coe (cellVolume D.basis) (markedKernel D hs F n t i j)
    (incoming D k)] with x hx
  rw [hx]
  refine Eq.trans ?_ (unfold_wave D x k (fun z => marked n σ t F.A x z i j)
    (marked_integrable hs F n t i j x (D.mom k)))
  apply integral_congr_ae
  filter_upwards [cellMode_coe D.basis (D.mom k)] with y hy
  rw [incoming,hy,mul_comm]
  rfl

theorem marked_pair (l k : TorusMode) :
    ⟪spinBasis D 4 (i,l),jetOp D.basis hs F n t (spinBasis D 4 (j,k))⟫ =
      ⟪cellBasis D l,markedCell D hs F n t i j k⟫ := by
  rw [spin_basis_vector,spin_basis_vector,inject_inner]
  have h := component D (UV.BoundedHop.kernel D.basis hs F n t) (markedKernel D hs F n t i j) i j
    1 (fun _ _ => (one_mul _).symm) (cellBasis D k)
  rw [one_smul] at h
  rw [jetOp]
  exact congrArg (fun x => inner ℂ (cellBasis D l) x) h

end UV.CellSpectrum