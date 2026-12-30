import UV.ExitSpectralSplit

/-! The common logarithm domain in the weak spectral calculus, with
arbitrary positive spectrum and no finite multiplicity assumption. -/
noncomputable section
namespace UV.HarmonicExit
open Real MeasureTheory Set

theorem log_bound {z v : ℝ} (hz : 0<z) (hv : 0<v) :
    |log (z+v)| ≤ |log z|+log (1+v) := by
  have h := log_pos (show 1<1+v by linarith)
  refine abs_le.mpr ⟨by linarith [neg_le_abs (log z),log_le_log hz (show z≤z+v by linarith)],?_⟩
  rcases le_total z 1 with e|e
  · exact (log_le_log (by positivity) (show z+v≤1+v by linarith)).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  have g := log_le_log (by positivity) (show z+v≤z*(1+v) by nlinarith)
  rw [log_mul hz.ne' (by positivity)] at g
  exact g.trans (add_le_add_right (le_abs_self _) _)

theorem weak_split {a : ℝ} (ha : 0<a) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hz : ∀ᵐ z ∂μ,0<z) (hi : Integrable log μ) :
    let F := fun z v => exitDensity a v * log (z+v)
    Integrable (Function.uncurry F) (μ.prod (volume.restrict (Ioi a))) ∧
    Integrable (twicePhi a) μ ∧
    (∫ z,twicePhi a z ∂μ) = -(∫ z,log z ∂μ) +
      ∫ v in Ioi a,exitDensity a v * ∫ z,log (z+v) ∂μ := by
  intro F
  let ν := volume.restrict (Ioi a)
  let f := fun v => exitDensity a v * log (1+v)
  have hf : Integrable f ν := (split_log ha zero_lt_one).1
  have hiF : Integrable (Function.uncurry F) (μ.prod ν) := by
    have w := (hi.abs.mul_prod (show Integrable (exitDensity a) ν from (mass_one ha).1)).add
      ((integrable_const (μ:=μ) (1:ℝ)).mul_prod hf)
    apply w.mono'
    · apply Measurable.aestronglyMeasurable
      unfold Function.uncurry F exitDensity
      fun_prop
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=ν)).ae hz,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Ioi)] with x hx hy
    have hv : 0<x.2 := ha.trans hy
    have hp : 0≤exitDensity a x.2 := by unfold exitDensity;positivity
    change ‖exitDensity a x.2 * log (x.1+x.2)‖ ≤ |log x.1| *exitDensity a x.2+1*f x.2
    rw [norm_eq_abs,abs_mul,abs_of_nonneg hp,one_mul]
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (log_bound hx hv) hp]
  have hg : Integrable (fun z => ∫ v,F z v ∂ν) μ := hiF.integral_prod_left
  have e : twicePhi a =ᵐ[μ] (fun z => -log z+∫ v,F z v ∂ν) :=
    hz.mono fun _ h => (split_log ha h).2
  refine ⟨hiF,(hi.neg.add hg).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_add (show Integrable (fun z => -log z) μ from hi.neg) hg,integral_neg,integral_integral_swap hiF]
  simp_rw [F,integral_const_mul]
  rfl

end UV.HarmonicExit
