import UV.CTFinishExternal

/-! Spacetime localization of a relative charged determinant.
A row of the Fourier kernel at (X,X) pairs the incoming mode with
every possible outgoing mode. This is a rank-one insertion in mode
space, tensored with the identity in the graded slots. -/

noncomputable section
open MeasureTheory Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology

namespace UV.SectorPlane

variable {P ι J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "Mat" => Matrix ι ι ℂ
local notation "Big" => Matrix (ι × J) (ι × J) ℂ

def ctRootProjector (k : J) (w : J → ℂ) : Big :=
  ctPack (fun i j => if j = k then w i • (1 : Mat) else 0)

theorem ct_root_projector_block (k : J) (w : J → ℂ) (i j : J) :
    ctBlock (ctRootProjector (ι := ι) k w) i j =
      if j = k then w i • (1 : Mat) else 0 := rfl

def ctRootFunctional (k : J) (w : J → ℂ) : Big →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (ι × J) ℝ ℂ).toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ Big).flip (ctRootProjector k w))

theorem ct_root_functional (k : J) (w : J → ℂ) (M : Big) :
    ctRootFunctional k w M = ∑ j, w j * (ctBlock M k j).trace := by
  change (M * ctRootProjector k w).trace = _
  rw [ct_block_trace,Finset.sum_eq_single k]
  · simp only [ct_block_mul,ct_root_projector_block,if_true,mul_smul_comm,mul_one,trace_sum,trace_smul,smul_eq_mul]
  · intro j _ hj
    simp only [ct_block_mul,ct_root_projector_block,if_neg hj,mul_zero,Finset.sum_const_zero,trace_zero]
  · simp

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Exact root insertion into the relative determinant with the temporal
source unchanged in its denominator. The source variable y is arbitrary. -/
theorem ct_root_logarithmic_derivative (D T : P → Big) (k : J) (w : J → ℂ) (t : ℝ) (y : P)
    (hd : (D y).det ≠ 0) :
    ctRelativeJacobi (ctPencil D T t) (fun z => T z * ctRootProjector k w)
      (fun z => (D z).det) y =
      ctRootFunctional k w ((ctPencil D T t y)⁻¹ * T y) := by
  have h : ctRelativeJacobi (ctPencil D T t) (fun z => T z * ctRootProjector k w)
      (fun z => (D z).det) y = ctJacobi (ctPencil D T t) (fun z => T z * ctRootProjector k w) y := by
    rw [ctRelativeJacobi,ctJacobi,deriv_div_const,div_div_div_cancel_right₀ hd]
  rw [h,ctJacobi_trace,← mul_assoc]
  rfl

/-- The local logarithm is the hopping integral of this same based
relative-determinant derivative. -/
def ctRootLog (D T : P → Big) (k : J) (w : J → ℂ) (y : P) :=
  ∫ t in Icc (0:ℝ) 1, ctRelativeJacobi (ctPencil D T t)
    (fun z => T z * ctRootProjector k w) (fun z => (D z).det) y

theorem ct_root_log_germ {D T : P → Big} (hD : Continuous D) (k : J) (w : J → ℂ)
    {x : P} (hu : IsUnit (D x)) :
    ctRootLog D T k w =ᶠ[𝓝 x] ctInterpolate D T (ctRootFunctional k w) (.root []) := by
  have h0 : (D x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  filter_upwards [hD.matrix_det.continuousAt.eventually_ne h0] with y hy
  simp only [ctRootLog,ct_root_logarithmic_derivative D T k w _ y hy]
  rfl

open scoped ContDiff in
theorem ct_root_log_jet {D T : P → Big} (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T)
    (us : List P) (k : J) (w : J → ℂ) {x : P}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, IsUnit (ctPencil D T t x)) :
    ctJet us (ctRootLog D T k w) x =
      ∫ t in Icc (0:ℝ) 1, ∑ j, w j *
        (ctBlock ((CTVariation.mixed us).eval (ctPencil D T t) T x) k j).trace := by
  have h0 : IsUnit (D x) := by simpa [ctPencil] using hu 0 ⟨le_rfl,zero_le_one⟩
  rw [ctJet_germ (ct_root_log_germ hD.continuous k w h0),
    ct_interpolate_jets hD hT _ us hu]
  simp only [ctInterpolate,ct_root_functional]

end UV.SectorPlane
