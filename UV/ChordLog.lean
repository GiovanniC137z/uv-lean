import UV.ChordWidth
import UV.ChordFinishNuclear

/-! Field-uniform logarithmic upper bound for the positive *ordinary*
relative determinant, with no smallness restriction on the charge. -/
noncomputable section
namespace UV.RelativeSoft
open Filter MeasureTheory Set Real Matrix UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator

open scoped ContDiff
open ChordUnits

def physicalSpin {d : ℝ} (hd : 0<d) (σ e m : ℝ) (A : OSFourSpace → OSFourSpace)
    (l k : RelativeSpinMode) :=
  (physicalBlock hd σ e A l.2 k.2*freeDiracPropagator m (boxMomentum d k.2)) l.1 k.1

theorem relative_chord_scaled_matrix {d L σ : ℝ} (hd : 0<d) (hl : 0<L) (hs : σ∈Ioc (0:ℝ) 1)
    (e m : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) :
    let h : Continuous (rescale L A) := by unfold rescale; fun_prop
    physicalSpin hd (L*σ) e m A = relativeSpinMatrix (mul_pos hl hd) hs e (L*m) h := by
  intro h
  funext i j
  exact congrArg (fun Z : DiracMatrix => Z i.1 j.1) (width hd hl hs e m hA i.2 j.2).symm

theorem relative_chord_log {d L m : ℝ} (hd : 0<d) (hl : 0<L) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ w∈Ioc (0:ℝ) L, ∀ e {A : OSFourSpace → OSFourSpace}
      (_ : ContDiff ℝ ∞ A), LatticePeriodic (boxBasis hd) A →
      ∃ D : ℝ, 0 < D ∧ Tendsto (fun s : Finset TorusMode =>
        (1+spinCut (physicalSpin hd w e m A) s).det) atTop (𝓝 (D:ℂ)) ∧
        log D ≤ C/w^4 := by
  obtain ⟨C,hC,H⟩ := relative_chord_smooth_bound (mul_pos hl hd) (mul_pos hl hm)
  refine ⟨C*L^4, by positivity,?_⟩
  intro w hw e A hA hp
  have hs : w/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos hw.1 hl,(div_le_one hl).mpr hw.2⟩
  have ha : ContDiff ℝ ∞ (rescale L A) := by unfold rescale; fun_prop
  have p := periodic hd hl hp
  obtain ⟨z,hz,b⟩ := H _ hs e ha p
  have tr := relative_chord_smooth_diagonal (mul_pos hl hd) (mul_pos hl hm) hs ha p e
  obtain ⟨pos,real⟩ := relative_chord_ordinary_positive (mul_pos hl hd) (mul_pos hl hm) hs e ha.continuous p tr hz
  have eq := relative_chord_scaled_matrix hd hl hs e m hA.continuous
  rw [mul_div_cancel₀ _ hl.ne'] at eq
  refine ⟨z.re,pos,?_,?_⟩
  · rw [eq,show (z.re:ℂ)=z from Complex.ext rfl real.symm]
    exact hz
  · rw [Real.log_le_iff_le_exp pos,←show C/(w/L)^4 = C*L^4/w^4 by rw [div_pow,div_div_eq_mul_div]]
    exact (Complex.re_le_norm _).trans b

end UV.RelativeSoft
