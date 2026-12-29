import UV.HeatLinkPolygonParseval

/-! The unnormalized cell Dirichlet form is exactly the squared physical momentum sum. Translation costs no factor from separating sine and cosine. -/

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

def grad (D : ChordFrame) (f : V → ℂ) :=
  ∑ i : Fin 4, mass D (direction f (osAxis i).val)

def translate (f : V → ℂ) (u : V) (x : V) := f (x+u)-f x

include h
theorem spectral :
    HasSum (fun k => ‖D.mom (-k)‖^2 * ‖amplitude D f k‖^2) (grad D f) := by
  have g (i : Fin 4) := parseval (h.dir (osAxis i).val)
  refine (hasSum_sum (s:=Finset.univ) (fun i _ => g i)).congr_fun fun k => ?_
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a := h.multiply (osAxis j).val (-k)
  rw [axis_val] at a
  simp only [amplitude,norm_mul,Real.norm_eq_abs,←a]
  ring

theorem translated (u : V) : Smooth D (translate f u) := by
  refine ⟨(h.cd.comp (contDiff_id.add contDiff_const)).sub h.cd,fun w x => ?_⟩
  rw [translate,translate,add_assoc,h.per w,h.per w]

theorem translation (u : V) :
    mass D (translate f u) ≤ ‖u‖^2 * grad D f := by
  refine hasSum_le (fun k => ?_) (parseval (translated h u)) ((spectral h).mul_left _)
  have a : coeff D (translate f u) (-k) =
      (phase (D.mom (-k)) (-u) - 1) * coeff D f (-k) := by
    have b : Integrable (fun x => phase (D.mom (-k)) x*f x) (cellVolume D.basis) := by
      simpa only [add_zero] using h.finite 0 (-k)
    rw [coeff]
    simp_rw [translate,mul_sub]
    rw [integral_sub (h.finite u (-k)) b,h.moved,sub_mul,one_mul]
    rfl
  have t := (unit_lip ⟪-u,D.mom (-k)⟫).trans (abs_real_inner_le_norm _ _)
  rw [norm_neg] at t
  rw [amplitude,a,norm_mul,norm_mul,amplitude,norm_mul]
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right t (norm_nonneg _)) (norm_nonneg _)) 2).trans_eq
  ring


end UV.SlabPhoton.Polygon
