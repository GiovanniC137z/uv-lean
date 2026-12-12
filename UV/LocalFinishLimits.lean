import UV.WindingDiracGaussian
import UV.LocalFinishScalar

/-! Four-dimensional Gaussian shifts and explicit bounds for tested amplitudes. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Real
open scoped ENNReal ComplexConjugate

theorem cut_bound {x : ℝ} (hx : 1≤x) :
    2^18*(x-1)^2/((x+48)*(2*x+1)*(49*x-48)^2) < min (3/4) (55/x^2) := by
  have h0 : 0<x := by linarith
  have hy : 0<49*x-48 := by linarith
  have hs : 49^2*(x-1)^2 < (49*x-48)^2 := by nlinarith
  have sq := sq_nonneg (49*x-48)
  apply lt_min
  · rw [div_lt_iff₀ (by positivity)]
    have h : 147≤(x+48)*(2*x+1) := by nlinarith
    nlinarith only [hs,sq,mul_le_mul_of_nonneg_right h sq]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h : 2*x^2≤(x+48)*(2*x+1) := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_right hs (pow_pos h0 2),
      mul_le_mul_of_nonneg_right h sq, mul_nonneg (sq_nonneg x) sq]

theorem tilt_bound {n : ℝ} (hn : 4≤n) :
    let w := √2
    (sinh w+w)*sinh w/(2*w*(n+2)^2) < 0.064 := by
  intro w
  have hw : w^2=2 := sq_sqrt (by norm_num)
  have hp : 0<w := sqrt_pos.mpr (by norm_num)
  have ha : 1.414<w := by nlinarith
  have hb : w<1.4144 := by nlinarith
  have he : exp 0.7072 ≤ 2.0295 := by
    have t := Real.exp_bound' (x:=0.7072) (by norm_num) (by norm_num)
      (n:=7) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at t
    linarith
  have he' : exp w ≤ 4.12 := by
    have ht := exp_le_exp.mpr (show w ≤ 0.7072+0.7072 by linarith)
    rw [exp_add] at ht
    nlinarith [exp_pos 0.7072]
  have hs : sinh w ≤ 1.94 := by
    have ht : 0.24 ≤ (exp w)⁻¹ := by
      rw [←one_div,le_div_iff₀ (exp_pos _)]
      linarith
    rw [sinh_eq,exp_neg]; linarith
  have hn' : 36 ≤ (n+2)^2 := by nlinarith
  have hn0 : 0<n := by linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [mul_le_mul hs hs (sinh_pos_iff.mpr hp).le (by norm_num),
    mul_le_mul hb.le hs (sinh_pos_iff.mpr hp).le (by norm_num),
    mul_le_mul ha.le hn' (by norm_num) hp.le]

theorem carrier_export {A : Type*} [Ring A] [Algebra ℝ A] (e : A) (he : e*e=1)
    {s ε : ℝ} (hs : s^2=1) (hε : ε^2=1) (g m : ℝ) :
    let u := ε • e
    u*(g • u)=g • (1:A) ∧ s • (u*((s*m) • u))=m • (1:A) := by
  intro u
  have hu : u*u=1 := by
    rw [show u=ε • e by rfl,smul_mul_assoc,mul_smul_comm,he,smul_smul,←pow_two,hε,one_smul]
  rw [mul_smul_comm g u u,hu,mul_smul_comm (s*m) u u,hu,smul_smul,←mul_assoc,←pow_two,hs,one_mul]
  exact ⟨rfl,rfl⟩

open scoped RealInnerProductSpace in
theorem heat_center {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] (k : V) (p : ι → V) (u : ι → ℝ)
    {t : ℝ} (ht : 0<t) (h : ∑ i,u i=t) :
    let b := t⁻¹ • ∑ i,u i • p i
    (∑ i,u i*‖k+p i‖^2)=t*‖k+b‖^2+∑ i,u i*‖p i-b‖^2 := by
  intro b
  have hb : ∑ i,u i • (p i-b)=0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,h]
    rw [show b=t⁻¹ • ∑ i,u i • p i by rfl,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,sub_self]
  have he (i : ι) : u i * ‖k+p i‖^2 = u i*‖k+b‖^2 +
      u i*‖p i-b‖^2+2*⟪k+b,u i • (p i-b)⟫ := by
    rw [show k+p i=k+b+(p i-b) by abel,norm_add_sq_real,real_inner_smul_right]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←inner_sum,hb,
    inner_zero_right,mul_zero,add_zero,←Finset.sum_mul,h]

theorem shifted_gaussian {ι : Type*} [Fintype ι] (p : ι → OSFourSpace)
    (u : ι → ℝ) (hu : ∀i,0≤u i) {t : ℝ} (ht : 0<t) (h : ∑ i,u i=t) :
    (∫⁻ k, ENNReal.ofReal (exp (-(∑ i,u i*‖k+p i‖^2)/2))) ≤
      ENNReal.ofReal ((2*π)^2/t^2) := by
  let b := t⁻¹ • ∑ i,u i • p i
  have hd : 0<t/2 := by positivity
  have q := ChargedWord.radial_value 0 hd b
  have e : ChargedWord.moment 0 = π^2 := by
    norm_num [ChargedWord.moment,Real.Gamma_two]
  have e' : ChargedWord.exponent 0 = -((2:ℕ):ℝ) := by norm_num [ChargedWord.exponent]
  rw [e,e',rpow_neg hd.le,rpow_natCast,←ENNReal.ofReal_mul (by positivity),
    show π^2*((t/2)^2)⁻¹=(2*π)^2/t^2 by ring] at q
  rw [←q]
  apply lintegral_mono
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [heat_center k p u ht h,ChargedWord.radial,pow_zero,one_mul,exp_le_exp]
  have hh : 0≤∑ i,u i*‖p i-b‖^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (sq_nonneg _)
  change -(t*‖k+b‖^2 + ∑ i,u i*‖p i-b‖^2)/2 ≤ _
  linarith

end UV.LocalLaws
