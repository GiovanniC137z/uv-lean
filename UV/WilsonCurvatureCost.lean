import UV.WilsonCurvatureUpper
import UV.WilsonCurvatureLower
import UV.WilsonMixedCurvature

/-! A squared integrated curvature multiplier supplies the two powers
of the momentum. Inserting the visited transverse covariance gives a
linear divergence at fixed positive depth. -/
noncomputable section
open Real UV.SectorPlane Filter
open scoped ENNReal Topology
namespace UV.LinkCurvature

def fourierFlux (p : Fin 4 → ℤ) (i j : Fin 4) (A : Fin 4 → ℂ) (h : ℝ) :=
  Complex.I * ((p i:ℂ)*A j-(p j:ℂ)*A i) * wilsonSegmentMark (p j) h

theorem perpendicular_flux (p : Fin 4 → ℤ) (j : Fin 4) (hp : p j=0)
    (A : Fin 4 → ℂ) (h : ℝ) :
    ∑ i, ‖fourierFlux p i j A h‖^2 = ‖wilsonIntegerMomentum p‖^2 * (h^2 * ‖A j‖^2) := by
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [fourierFlux,hp,Int.cast_zero,zero_mul,sub_zero,wilson_segment_zero,norm_mul,
    Complex.norm_I,Complex.norm_intCast,Complex.norm_real,Real.norm_eq_abs,wilsonIntegerMomentum,
    PiLp.toLp_apply,one_mul,mul_pow,sq_abs]
  ring

theorem contact_item (L h R : ℝ) (j : Fin 4) (k : OrderedHopWinding) :
    let p := point j k
    item L h R j k =
    if ‖wilsonIntegerMomentum p‖ ≤ R then
      ENNReal.ofReal (‖wilsonIntegerMomentum p‖^2 * h^2) * wilsonVisitDiagonal L j p else 0 := by
  dsimp only [item]
  congr 1
  rw [wilsonContactLine,point,Fin.insertNth_apply_same,wilson_segment_zero,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]

theorem linear_growth {L : ℝ} (hL : 0<L) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ h ∈ Set.Icc (1:ℝ) 2, ∀ j, ∀ R ≥ (4:ℝ),
      ENNReal.ofReal (R*c) ≤ cost L h R j ∧ cost L h R j ≤ ENNReal.ofReal (R*C) :=
  ⟨slope L/4,156/L,by unfold slope; positivity,by positivity, fun _ hh j _ hr =>
    ⟨cutoff_lower hL hh.1 hr j,cutoff_upper hL hh (by linarith) j⟩⟩

theorem cutoff_diverges {L h : ℝ} (hL : 0<L) (hh : 1≤h) (j : Fin 4) :
    Tendsto (fun R => cost L h R j) atTop (𝓝 ⊤) := by
  have he : Tendsto (fun R : ℝ => ENNReal.ofReal (R*(slope L/4))) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const (by unfold slope;positivity))
  exact tendsto_nhds_top_mono he ((eventually_ge_atTop 4).mono fun _ hr => cutoff_lower hL hh hr j)

end UV.LinkCurvature
