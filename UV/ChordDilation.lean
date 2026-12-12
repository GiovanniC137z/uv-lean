import UV.ChordPositive
import UV.RelativeChordLiftedColumn

/-! Coordinate change for the charged width.  The spinor numerator, connection
one-form and four-dimensional Jacobians are transformed together. -/
noncomputable section
namespace UV.RelativeSoft
open Filter MeasureTheory Set Real Matrix UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator


open scoped Pointwise RealInnerProductSpace
namespace ChordUnits
local notation "V" => OSFourSpace
variable {L σ : ℝ}
def rescale (L : ℝ) (A : V → V) := fun x : V => L • A (L • x)

theorem box (hd : ChordFrame) (hl : 0<L) :
    ((hd.dilate hl).basis).map (LinearEquiv.smulOfNeZero ℝ V L hl.ne') = hd.basis := by
  ext i : 1
  exact (LinearEquiv.smulOfNeZero ℝ V L hl.ne').apply_symm_apply _

theorem periodic (hd : ChordFrame) (hl : 0<L) {A : V → V} (hp : LatticePeriodic (hd.basis) A) :
    LatticePeriodic ((hd.dilate hl).basis) (rescale L A) := by
  intro w x
  have hw : L • (w:V) ∈ NormalReciprocalLattice (hd.basis) := by
    rw [←box hd hl]
    have aux (y : V) (hy : y ∈ NormalReciprocalLattice ((hd.dilate hl).basis)) :
        L • y ∈ NormalReciprocalLattice (((hd.dilate hl).basis).map
          (LinearEquiv.smulOfNeZero ℝ V L hl.ne')) := by
      induction hy using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨i,rfl⟩ := h
        exact Submodule.subset_span ⟨i,rfl⟩
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add x y _ _ h g => rw [smul_add]; exact Submodule.add_mem _ h g
      | smul a x _ h => rw [smul_comm]; exact Submodule.smul_mem _ _ h
    exact aux _ w.property
  unfold rescale
  rw [smul_add,hp ⟨_,hw⟩]

theorem slash (L : ℝ) (z : V) : diracSlash (L • z) = (L:ℂ) • diracSlash z := by
  simp only [diracSlash,Finset.smul_sum,smul_smul,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]

theorem propagator (hl : 0<L) (m : ℝ) (q : V) :
    freeDiracPropagator (L*m) (L • q) = (L:ℂ)⁻¹ • freeDiracPropagator m q := by
  have h : freeDiracNumerator (L*m) (L • q) = (L:ℂ) • freeDiracNumerator m q := by
    simp only [freeDiracNumerator,slash,smul_add,smul_smul,Complex.ofReal_mul,mul_comm]
  rw [freeDiracPropagator,freeDiracPropagator,h,norm_smul,Real.norm_of_nonneg hl.le,
      smul_smul,smul_smul,show (L*‖q‖)^2 + (L*m)^2 = L^2*(‖q‖^2+m^2) by ring]
  push_cast
  rw [mul_inv,←inv_pow,sq,mul_right_comm,mul_assoc (L:ℂ)⁻¹ (L:ℂ)⁻¹ (L:ℂ),inv_mul_cancel₀ (by exact_mod_cast hl.ne'),mul_one]

theorem scaled_lift (hl : 0<L) (hs : 0<σ) (e : ℝ) (A : V → V) (x z : V) (i j : Fin 4) :
    liftedEntry σ e (rescale L A) x z i j =
      (L:ℂ)^5 * liftedEntry (L*σ) e A (L • x) (L • z) i j := by
  have p : chordPhase e (rescale L A) x z = chordPhase e A (L • x) (L • z) := by
    simp only [chordPhase,rescale,smul_add,smul_comm L _ z,real_inner_smul_right,real_inner_smul_left]
  have q : density σ z/(2*σ^2) = L^6 * (density (L*σ) (L • z)/(2*(L*σ)^2)) := by
    rw [density_eq,density_eq,norm_smul,Real.norm_of_nonneg hl.le,
      show -(L*‖z‖)^2 / (4*(L*σ)^2) = -‖z‖^2 / (4*σ^2) by field_simp]
    field_simp
  simp only [liftedEntry,p,spinKernel,slash,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,q]
  push_cast
  ring

end ChordUnits
end UV.RelativeSoft
