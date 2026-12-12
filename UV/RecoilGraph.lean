import UV.RecoilLaw
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Direct transverse graph with the full recoil spectrum. The spectral
law varies with the phase, including inside the base-mass integral. -/
noncomputable section
open Real MeasureTheory Set ProbabilityTheory
namespace UV.Recoil

def phase (L r s : ℝ) := L^2*r*(√(r^2+s)+r)
def majorant (L I b r : ℝ) :=
  if r≤1 then 1/√b else (4*I/(L^2)^2+√2*L/L^2)/r^2

theorem radial (L I b : ℝ) : IntegrableOn (majorant L I b) (Ioi 0) := by
  have hi : IntegrableOn (majorant L I b) (Ioc 0 1) := by
    apply (integrableOn_const (C:=1/√b) (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp [majorant,hr.2]
  have ho : IntegrableOn (majorant L I b) (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one).const_mul
      (4*I/(L^2)^2+√2*L/L^2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h : 1<r := hr
    simp [majorant,not_le.mpr h,Real.rpow_neg (by linarith : 0≤r),div_eq_mul_inv]
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hi.union ho

variable (μ : Kernel ℝ ℝ) [IsMarkovKernel μ]

def average (L r s : ℝ) :=
  ∫ x, 1/(r+energy r s L x) ∂μ (phase L r s)

theorem measurable_average (L : ℝ) :
    Measurable fun z : ℝ × ℝ => average μ L z.1 z.2 := by
  let g := fun z : ℝ × ℝ => phase L z.1 z.2
  have hg : Measurable g := by unfold g phase; fun_prop
  let f := fun z : (ℝ × ℝ) × ℝ => 1/(z.1.1+energy z.1.1 z.1.2 L z.2)
  have hf : StronglyMeasurable f := by
    apply Measurable.stronglyMeasurable
    unfold f energy
    fun_prop
  exact (hf.integral_kernel_prod_right' (κ:=μ.comap g hg)).measurable

theorem bound {L I b r s : ℝ} (hL : 0<L) (hI : 0≤I) (hb : 0<b)
    (hr : 0<r) (hs : b≤s) (law : ∀ t>0, Law (μ t) t I) :
    0 ≤ average μ L r s ∧ average μ L r s ≤ majorant L I b r := by
  have h := hb.trans_le hs
  have ht : 0 < phase L r s := by unfold phase; positivity
  obtain ⟨_,h₁,h₂⟩ := inclusive (r:=r) (s:=s) (L:=L) (law _ ht) ht hr h.le hL
  refine ⟨integral_nonneg (fun x => by unfold energy;positivity),?_⟩
  unfold majorant
  split
  · exact h₁.trans (one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_of_le hr.le (sqrt_le_sqrt (by nlinarith))))
  rename_i h'
  have h1 : 1≤r := le_of_not_ge h'
  have hw : 1 ≤ r+√(r^2+s) := by linarith [sqrt_nonneg (r^2+s)]
  have hp : L^2*r^2 ≤ phase L r s := by
    unfold phase
    nlinarith only [show 0 ≤ L^2*r*√(r^2+s) by positivity]
  have hq : (L^2)^2*r^2 ≤ (phase L r s)^2*(r+√(r^2+s)) := by
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) hw)
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : r ≤ r^2) (sq_nonneg _)) hp
  rw [add_div,div_div,div_div]
  exact h₂.trans (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hq)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hp))

theorem graph {L I b : ℝ} (hL : 0<L) (hI : 0≤I) (hb : 0<b)
    (law : ∀ t>0, Law (μ t) t I) (ρ : Measure ℝ)
    (gap : ∀ᵐ s ∂ρ, b ≤ s) (first : Integrable (fun s => s) ρ) :
    Integrable (fun z : ℝ × ℝ => z.1*z.2/√(z.1^2+z.2)*average μ L z.1 z.2)
      ((volume.restrict (Ioi 0)).prod ρ) := by
  haveI : IsFiniteMeasure ρ := by
    apply (integrable_const_iff_isFiniteMeasure hb.ne').mp
    apply first.mono' aestronglyMeasurable_const
    simpa only [Real.norm_of_nonneg hb.le] using gap
  apply ((radial L I b).mul_prod first).mono'
  · apply Measurable.aestronglyMeasurable
    exact Measurable.mul (by fun_prop) (measurable_average μ L)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae gap] with z hr hs
  have h : 0<z.1 := hr
  have hp := hb.trans_le hs
  have hw : z.1 ≤ √(z.1^2+z.2) := le_sqrt_of_sq_le (by linarith)
  obtain ⟨hn,hb'⟩ := bound μ hL hI hb h hs law
  rw [Real.norm_of_nonneg (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show z.1*z.2/√(z.1^2+z.2) ≤ z.2 from (div_le_iff₀ (h.trans_le hw)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hw hp.le])) hn)
  exact (mul_le_mul_of_nonneg_left hb' hp.le).trans_eq (mul_comm _ _)

end UV.Recoil
