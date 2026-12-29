import UV.CriticalWilsonSmoothTest
import UV.ZeroCellBasis
import UV.ZeroKuboMoves
import UV.ZeroKuboPhase

/-! Parseval on the physical period cell, with the ordinary (unnormalized) volume and the real orthonormal axes of the selected sector plane. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Polygon

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.ExtendCurvaturePotential UV.NextCurvatureLaw UV.CellSpectrum Periodic
open UV.CriticalWilson.Modes
variable {R : ℝ} {D : ChordFrame}
variable {f : V → ℂ} (h : Smooth D f)
local notation "λD" => HeatLinkMarks.cellVolume D.basis

def amplitude (D : ChordFrame) (f : V → ℂ) (k : TorusMode) :=
  ((√(cellSize D.basis))⁻¹ : ℝ) * coeff D f (-k)

def mass (D : ChordFrame) (f : V → ℂ) := ∫ x, ‖f x‖^2 ∂cellVolume D.basis

theorem reverse_phase (D : ChordFrame) (x : V) (k : TorusMode) :
    conj (phase (D.mom k) x) = phase (D.mom (-k)) x := by
  have z : D.mom (-k) = -D.mom k := by simpa using D.sub 0 k
  rw [z,phase,phase,inner_neg_right,←Complex.exp_conj]
  simp

include h
theorem cell_mem : MemLp f 2 λD := by
  obtain ⟨C,_,b⟩ := h.sup
  exact MemLp.of_bound h.cd.continuous.aestronglyMeasurable C (ae_of_all _ b)

theorem cell_amplitude (k : TorusMode) :
    inner ℂ (cellBasis D k) ((cell_mem h).toLp f) = amplitude D f k := by
  rw [L2.inner_def,amplitude,coeff,←integral_const_mul,basis_vector,incoming]
  apply integral_congr_ae
  filter_upwards [(cell_mem h).coeFn_toLp,cellMode_coe D.basis (D.mom k)] with x a b
  rw [a,b,normalizedWave,RCLike.inner_apply,map_mul,Complex.conj_ofReal,reverse_phase]
  ring

theorem parseval : HasSum (fun k => ‖amplitude D f k‖^2) (mass D f) := by
  let u := (cell_mem h).toLp f
  have j : ‖u‖^2 = mass D f := by
    have p := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) u u)
    rw [← integral_re (L2.integrable_inner (𝕜:=ℂ) _ _)] at p
    simp only [←norm_sq_eq_re_inner] at p
    rw [p,mass]
    exact integral_congr_ae ((cell_mem h).coeFn_toLp.mono fun _ q => congrArg (fun y => ‖y‖^2) q)
  simp_rw [←cell_amplitude h,←j]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal) ((cellBasis D).repr u)


end UV.SlabPhoton.Polygon
