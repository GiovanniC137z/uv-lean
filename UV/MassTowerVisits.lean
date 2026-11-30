import UV.MassTowerGap
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Optical visit integrals in the countable mass model. All marks of
one visit evaluate at the same radius. -/

noncomputable section
open MeasureTheory Real Set Filter
namespace UV.MassTower

/-- Change from the normalized radial volume to the physical readout height. -/
theorem visit_change (F : ℝ → ℝ) :
    (∫ r in Ioc (0:ℝ) 1, 5*r^4*F (r^((1:ℝ)/3))) = ∫ a in Ioc (0:ℝ) 1, 15*a^14*F a := by
  let S := Ioc (0:ℝ) 1
  have hc (a : ℝ) (ha : 0≤a) : (a^3)^((1:ℝ)/3)=a := by
    rw [←rpow_natCast_mul ha]; norm_num
  have hi : (fun a : ℝ => a^3) '' S=S := by
    ext r
    constructor
    · rintro ⟨a,⟨h,h'⟩,rfl⟩
      exact ⟨pow_pos h _,pow_le_one₀ h.le h'⟩
    · rintro ⟨h,h'⟩
      refine ⟨r^((1:ℝ)/3),⟨rpow_pos_of_pos h _,rpow_le_one h.le h' (by norm_num)⟩,?_⟩
      change (r^((1:ℝ)/3))^3=r
      rw [←rpow_mul_natCast h.le]; norm_num
  have ht := integral_image_eq_integral_deriv_smul_of_monotoneOn (s := S) (f := fun a : ℝ => a^3)
    (f' := fun a => 3*a^2) measurableSet_Ioc
    (fun a _ => by simpa using (hasDerivAt_pow 3 a).hasDerivWithinAt)
    (fun a ha b _ h => pow_le_pow_left₀ ha.1.le h _)
    (fun r => 5*r^4*F (r^((1:ℝ)/3)))
  rw [hi] at ht
  apply ht.trans
  apply setIntegral_congr_fun measurableSet_Ioc
  intro a ha
  change (3*a^2)*(5*(a^3)^4*F ((a^3)^((1:ℝ)/3)))=_
  rw [hc _ ha.1.le]; ring

def readout (k : ℝ) := ∫ r in Ioc (0:ℝ) 1, 5*r^4*exp (-(r^((1:ℝ)/3))*k)

theorem readout_laplace (k : ℝ) : readout k = ∫ a in Ioc (0:ℝ) 1, 15*a^14*exp (-a*k) :=
  visit_change (fun a => exp (-a*k))

theorem readout_zero : readout 0=1 := by
  simp only [readout_laplace,mul_zero,exp_zero,mul_one,
    ←intervalIntegral.integral_of_le (zero_le_one : (0:ℝ)≤1)]; norm_num

theorem readout_tail {k : ℝ} (hk : 0<k) : readout k≤15*Gamma 15/k^15 := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (show 0<(15:ℝ) by norm_num) hk
  norm_num only [show (15:ℝ)-1=14 by norm_num,rpow_ofNat] at he
  have hi := Integrable.of_integral_ne_zero (f := fun t : ℝ => t^14*exp (-(k*t))) (μ := volume.restrict (Ioi 0))
    (by rw [he]; have := Gamma_pos_of_pos (by norm_num : 0<(15:ℝ)); positivity)
  rw [readout_laplace]
  simp_rw [mul_assoc (15:ℝ),integral_const_mul]
  have h := setIntegral_mono_set hi (ae_of_all _ fun t => mul_nonneg (by positivity) (exp_pos _).le)
    (Eventually.of_forall (fun _ h => h.1) : Ioc (0:ℝ) 1 ≤ᵐ[volume] Ioi 0)
  calc _ = 15*(∫ t in Ioc (0:ℝ) 1,t^14*exp (-(k*t))) := by congr 1; apply integral_congr_ae; filter_upwards with t; ring_nf
       _ ≤ _ := by rw [he] at h; refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤15)).trans_eq ?_; simp only [one_div,inv_pow]; ring

def markedHeatCost (x a : ℝ) := a^(14:ℕ)*a^(-(5/2):ℝ)*(1+a^(-(1/4):ℝ))*a^(-x)

private theorem mark_powers (x : ℝ) {a : ℝ} (ha : 0<a) :
    markedHeatCost x a = a^((23/2:ℝ)-x)+a^((45/4:ℝ)-x) := by
  unfold markedHeatCost
  rw [mul_add,mul_one,add_mul,←rpow_natCast]
  repeat rw [←rpow_add ha]
  congr 1 <;> congr 1 <;> norm_num <;> ring

/-- Exact inverse-power budget for the integrated spatial and internal
Hilbert--Schmidt envelope, including the coincident-mark endpoint. -/
theorem marked_heat_criterion (x : ℝ) :
    IntegrableOn (markedHeatCost x) (Ioc (0:ℝ) 1) ↔ x<49/4 := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  constructor
  · intro hi
    have H : IntegrableOn (fun a : ℝ => a^((45/4:ℝ)-x)) (Ioo (0:ℝ) 1) := hi.mono'
      (by fun_prop) ((ae_restrict_mem measurableSet_Ioo).mono fun a ha => by
        rw [Real.norm_of_nonneg (rpow_nonneg ha.1.le _),mark_powers x ha.1]; linarith [rpow_nonneg ha.1.le (23/2-x)])
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp H]
  · intro hx
    have h₁ := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (show (-1:ℝ)<23/2-x by linarith)
    have h₂ := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (show (-1:ℝ)<45/4-x by linarith)
    exact (h₁.add h₂).congr ((ae_restrict_mem measurableSet_Ioo).mono fun a ha => (mark_powers x ha.1).symm)

theorem marked_heat_integral {x : ℝ} (hx : x<49/4) :
    (∫ a in Ioc (0:ℝ) 1, markedHeatCost x a)=(25/2-x)⁻¹+(49/4-x)⁻¹ := by
  have power (q : ℝ) (hq : -1<q) : IntegrableOn (fun a : ℝ => a^q) (Ioc (0:ℝ) 1) ∧
      (∫ a in Ioc (0:ℝ) 1, a^q)=(q+1)⁻¹ := by
    refine ⟨by rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hq,?_⟩
    rw [←intervalIntegral.integral_of_le zero_le_one,integral_rpow (Or.inl hq),one_rpow,zero_rpow (by linarith),sub_zero,one_div]
  have h₁ := power (23/2-x) (by linarith)
  have h₂ := power (45/4-x) (by linarith)
  rw [setIntegral_congr_fun measurableSet_Ioc (fun a ha => mark_powers x ha.1),integral_add h₁.1 h₂.1,h₁.2,h₂.2]
  ring_nf

def pairKernelEnvelope (k : ℝ) := k*(∫ a in Ioc (0:ℝ) 1, a^14*(1+a^(-(1/4):ℝ))*exp (-(a*k)^2))

private theorem gaussian_moment {q k : ℝ} (hq : -1<q) (hk : 0<k) :
    let f := fun a : ℝ => a^q*exp (-(a*k)^2)
    IntegrableOn f (Ioc 0 1) ∧ (∫ a in Ioc (0:ℝ) 1, f a) ≤ (Gamma ((q+1)/2)/2)*k^(-(q+1)) := by
  intro f
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (by norm_num) hq (sq_pos_of_pos hk)
  have H : (∫ x in Ioi (0:ℝ), f x)=(Gamma ((q+1)/2)/2)*k^(-(q+1)) := by
    change (∫ x in Ioi (0:ℝ), x^q*exp (-(x*k)^2))=_
    simp only [rpow_ofNat] at h
    have E (x : ℝ) : -(x*k)^2= -(k^2)*x^2 := by ring
    simp_rw [E,h]
    rw [←rpow_natCast_mul hk.le,show ((↑(2:ℕ):ℝ)*(-(q+1)/2))= -(q+1) by push_cast; ring]
    ring
  have hi : IntegrableOn f (Ioi 0) := Integrable.of_integral_ne_zero (by
    rw [H]; exact (mul_pos (by have := Gamma_pos_of_pos (show 0<(q+1)/2 by linarith); positivity) (rpow_pos_of_pos hk _)).ne')
  refine ⟨hi.mono_set (fun _ h => h.1),?_⟩
  refine (setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono fun a ha =>
    mul_nonneg (rpow_nonneg ha.le _) (exp_pos _).le) (Eventually.of_forall (fun _ h => h.1))).trans_eq H

/-- The hard-momentum majorant for the independently averaged pair hop.
The exact two Gaussian powers imply the manuscript's order-thirteen bound. -/
theorem pair_kernel_tail {k : ℝ} (hk : 1≤k) :
    pairKernelEnvelope k ≤ ((Gamma (15/2)+Gamma (59/8))/2)*k^(-(55/4):ℝ) := by
  have hp : 0<k := zero_lt_one.trans_le hk
  let f := fun (q a : ℝ) => a^q*exp (-(a*k)^2)
  have h₁ := gaussian_moment (k := k) (q := 14) (by norm_num) hp
  have h₂ := gaussian_moment (k := k) (q := 55/4) (by norm_num) hp
  have he (a : ℝ) (ha : a∈Ioc (0:ℝ) 1) : a^14*(1+a^(-(1/4):ℝ))*exp (-(a*k)^2) = f 14 a+f (55/4) a := by
    dsimp [f]
    rw [mul_add,mul_one,add_mul,←rpow_natCast (n := 14),←rpow_add ha.1]
    norm_num
  rw [pairKernelEnvelope,setIntegral_congr_fun measurableSet_Ioc he,integral_add h₁.1 h₂.1]
  apply (mul_le_mul_of_nonneg_left (add_le_add h₁.2 h₂.2) hp.le).trans
  norm_num only [show ((14:ℝ)+1)/2=15/2 by norm_num,show ((55/4:ℝ)+1)/2=59/8 by norm_num,
    show -((14:ℝ)+1) = -15 by norm_num,show -((55/4:ℝ)+1)= -(59/4) by norm_num]
  have hpow (p : ℝ) : k*k^p=k^(1+p) := by rw [rpow_add hp, rpow_one]
  rw [mul_add,mul_left_comm k,mul_left_comm k,hpow,hpow]
  norm_num only [show (1:ℝ)+ -15= -14 by norm_num,show (1:ℝ)+ -(59/4)= -(55/4) by norm_num]
  have bound := rpow_le_rpow_of_exponent_le hk (show (-14:ℝ)≤ -(55/4) by norm_num)
  have hγ : 0≤Gamma (15/2)/2 := (div_pos (Gamma_pos_of_pos (by norm_num)) (by norm_num)).le
  linarith only [mul_le_mul_of_nonneg_left bound hγ]

end UV.MassTower
