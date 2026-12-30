import UV.HarmonicExitResolvent

/-! Exact logarithmic splitting of the positive spectral multiplier. Both weighted logarithms are integrable separately. -/
noncomputable section
open Real MeasureTheory Set
namespace UV.HarmonicExit

theorem mass_one {a : ℝ} (ha : 0<a) :
    IntegrableOn (exitDensity a) (Ioi a) ∧ (∫ v in Ioi a, exitDensity a v)=1 := by
  have h := exit_probability ha le_rfl
  rw [div_self (by positivity : a^2≠0)] at h
  refine ⟨?_,h⟩
  by_contra no
  exact one_ne_zero (h.symm.trans (integral_undef no))

theorem relative_pos {a z : ℝ} (ha : 0<a) (hz : 0<z) : 0<twicePhi a z := by
  rw [harmonic_log ha hz]
  have h := log_le_sub_one_of_pos (show 0<1+z/a by positivity)
  have hi : a^2/z^2*log (1+z/a)≤a/z := by
    calc
      _ ≤ a^2/z^2*(z/a) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp
  linarith [log_pos (show 1<1+a/z from lt_add_of_pos_right _ (by positivity))]

theorem split_log {a z : ℝ} (ha : 0<a) (hz : 0<z) :
    IntegrableOn (fun v => exitDensity a v * log (z+v)) (Ioi a) ∧
    twicePhi a z = -log z + ∫ v in Ioi a, exitDensity a v * log (z+v) := by
  let f := fun v => log ((z+v)/z)*exitDensity a v
  let g := fun v => exitDensity a v * log z
  let k := fun v => exitDensity a v * log (z+v)
  have hr := relative_spectrum ha hz
  have hf : IntegrableOn f (Ioi a) := by
    by_contra no
    exact (relative_pos ha hz).ne' (hr.trans (integral_undef no))
  have hg : IntegrableOn g (Ioi a) := (mass_one ha).1.mul_const _
  have he : k =ᵐ[volume.restrict (Ioi a)] (fun v => f v + g v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have := ha.trans hv
    dsimp only [f,g,k]
    rw [log_div (by positivity) hz.ne']
    ring
  refine ⟨(hf.add hg).congr he.symm,?_⟩
  change _ = -log z + ∫ v in Ioi a, k v
  rw [integral_congr_ae he,integral_add hf hg]
  unfold g f
  rw [integral_mul_const,(mass_one ha).2,hr]
  ring

end UV.HarmonicExit
