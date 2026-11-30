import UV.HeatLinkGroundComparison
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Proper-time integration of the marked root-pair heat trace and its
radial endpoint. The variable r is the positive midpoint displacement. -/

noncomputable section
open MeasureTheory Real Set Filter UV.HeatLinkGround
open scoped Topology
namespace UV.MarkedRoot

def modelKernel (b t : ℝ) := exp (-b/t)/t^4

theorem inverse_gamma {b : ℝ} (hb : 0<b) :
    IntegrableOn (modelKernel b) (Ioi 0) ∧ (∫ t in Ioi (0:ℝ),modelKernel b t)=2/b^3 := by
  have hs := integral_comp_rpow_Ioi (fun u : ℝ => u^2*exp (-(b*u))) (p := -1) (by norm_num)
  have h := integral_rpow_mul_exp_neg_mul_Ioi (show 0<(3:ℝ) by norm_num) hb
  norm_num only [show (3:ℝ)-1=2 by norm_num,rpow_ofNat] at h
  have hg : Gamma 3=2 := by
    norm_num [show (3:ℝ)=(2:ℕ)+1 by norm_num,Gamma_nat_eq_factorial]
  have he : (∫ t in Ioi (0:ℝ),modelKernel b t)=2/b^3 := by
    rw [←show (1/b)^3*Gamma 3=2/b^3 by rw [hg]; ring,←h,←hs]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [modelKernel,abs_neg,abs_one,one_mul,smul_eq_mul,show (-1:ℝ)-1= -(2:ℝ) by norm_num,
      rpow_neg hx.le,rpow_one,rpow_ofNat]
    rw [show -b/x= -(b*x⁻¹) by ring]; ring
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by positivity)),he⟩

def freeLog (H : ℝ → ℝ) (r : ℝ) := (2*π)⁻¹*(∫ t in Ioi (0:ℝ),exp (-r^2/t)*H t/t^2)

def remainder (h : ℝ) (H : ℝ → ℝ) (t : ℝ) := (H t-h/t^2)/t^2

/-- Sufficient heat-trace input: exponentially accurate short-time Weyl
term and a bounded late-time trace. This part does not assume an
asymptotic for the integrated log weight. -/
theorem remainder_integrable {H : ℝ → ℝ} (hH : Measurable H) {h C d L : ℝ}
    (hd : 0<d)
    (hs : ∀ t∈Ioc (0:ℝ) 1, |H t-h/t^2| ≤ C*exp (-d/t)/t^2)
    (hl : ∀ t∈Ioi (1:ℝ), |H t|≤L) :
    IntegrableOn (remainder h H) (Ioi 0) := by
  have hM : Measurable (remainder h H) := by unfold remainder; fun_prop
  have hI : IntegrableOn (fun t => C*modelKernel d t) (Ioi 0) := (inverse_gamma hd).1.const_mul C
  have hsmall : IntegrableOn (remainder h H) (Ioc 0 1) := by
    apply (hI.mono_set (fun t (ht : t∈Ioc (0:ℝ) 1) => ht.1)).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [remainder,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg t)]
    apply (div_le_div_of_nonneg_right (hs t ht) (sq_nonneg _)).trans_eq
    unfold modelKernel; ring
  have hlarge : IntegrableOn (remainder h H) (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one).const_mul (L+|h|)).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1<t := ht
    have h₂ : 1≤t^2 := one_le_pow₀ ht'.le
    have hbound : |h/t^2|≤|h| := by rw [abs_div,abs_of_nonneg (sq_nonneg t)]; exact div_le_self (abs_nonneg _) h₂
    rw [remainder,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg t),rpow_neg (zero_le_one.trans ht'.le),rpow_ofNat,←div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (abs_sub _ _).trans (add_le_add (hl t ht) hbound)
  apply (hsmall.union hlarge).mono_set
  intro t ht
  by_cases ht' : t≤1
  · exact Or.inl ⟨ht,ht'⟩
  · exact Or.inr (lt_of_not_ge ht')

theorem free_log_estimate {H : ℝ → ℝ} {V : ℝ}
    (hR : IntegrableOn (remainder (3*V/(16*π^2)) H) (Ioi 0)) :
    ∃ C : ℝ, 0≤C ∧ ∀ r : ℝ, 0<r → |freeLog H r-(3*V/(16*π^3))/r^6|≤C := by
  let h := 3*V/(16*π^2)
  let R := remainder h H
  let μ := volume.restrict (Ioi (0:ℝ))
  let c := (2*π)⁻¹
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c*(∫ t, ‖R t‖ ∂μ),mul_nonneg hc.le (integral_nonneg fun _ => norm_nonneg _),?_⟩
  intro r hr
  let e := fun t : ℝ => exp (-r^2/t)
  have he : Measurable e := by unfold e; fun_prop
  have hpt (t : ℝ) (ht : 0<t) : ‖e t * R t‖ ≤ ‖R t‖ := by
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ht.le))
  have hi : Integrable (fun t => e t * R t) μ := hR.norm.mono' (he.aestronglyMeasurable.mul hR.1)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hpt t ht)
  have hq := inverse_gamma (sq_pos_of_pos hr)
  have hid (t : ℝ) (ht : t∈Ioi (0:ℝ)) : exp (-r^2/t)*H t/t^2=h*modelKernel (r^2) t+e t*R t := by
    unfold modelKernel e R remainder
    field_simp [ne_of_gt (show 0<t from ht)]; ring
  have eq : freeLog H r=(3*V/(16*π^3))/r^6+c*(∫ t, e t*R t ∂μ) := by
    rw [freeLog,setIntegral_congr_fun measurableSet_Ioi hid,integral_add (hq.1.const_mul h) hi,integral_const_mul,hq.2]
    dsimp [h,c,μ]; ring
  rw [eq,add_sub_cancel_left,abs_mul,abs_of_pos hc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm hR.norm
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hpt t ht))

end UV.MarkedRoot
