import UV.SwitchedFinishDisplays
import UV.OpticalPairVolume
import Mathlib.Probability.Moments.Covariance

/-! Optical power comparison, frozen slots, and coefficients of
the common-vacuum quotient. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

open private UV.OpticalPairVolume.mono_of_rate from UV.OpticalPairVolume

theorem optical_rate {κ α γ r:ℝ} (hk:0<κ) (hr:0<r) (cap:r≤1) (gap:α/2≤γ) :
    let τ := κ*r^α
    let a := r^γ
    let w := r^(-(γ-α/2))
    κ/(1+sqrt κ)*w ≤ (τ/a^2)/(1+sqrt τ/a) ∧
      (τ/a^2)/(1+sqrt τ/a) ≤ sqrt κ*w := by
  intro τ a w
  have h : sqrt τ/a=sqrt κ*w := by
    unfold τ a w
    rw [sqrt_mul hk.le,sqrt_eq_rpow (r^α),←Real.rpow_mul hr.le,
      show -(γ-α/2)=α*(1/2)-γ by ring,Real.rpow_sub hr,←mul_div_assoc]
    ring
  have big : 1≤w := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr cap (by linarith)
  have pw := zero_lt_one.trans_le big
  have q : τ/a^2=(sqrt κ*w)^2 := by
    rw [←h,div_pow,sq_sqrt (show 0≤τ by unfold τ;positivity)]
  rw [q,h]
  have pos : 0<1+sqrt κ*w := by positivity
  constructor
  · rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) pos,mul_pow,sq_sqrt hk.le]
    nlinarith only [mul_le_mul_of_nonneg_left big (show 0≤κ*w by positivity)]
  · rw [div_le_iff₀ pos]
    nlinarith [mul_nonneg (sqrt_nonneg κ) pw.le]

theorem frozen_slot_value {m T B:ℝ} (hm:0<m) (ht:0≤T) (hb:0≤B)
    (P : PairEvolution m T (fun _=>B)) :
    P.vacuum T = exp (-m*T)*(cosh (T*sqrt (m^2+B^2))+
      m/sqrt (m^2+B^2)*sinh (T*sqrt (m^2+B^2))) := by
  let Q := frozenEvolution hm B T
  let x (s:ℝ) := P.vacuum s - Q.vacuum s
  let y (s:ℝ) := P.pair s - Q.pair s
  let F (s:ℝ) := -(exp (-(2*B*s))*(x s^2+y s^2))
  have c : ContinuousOn F (Icc 0 T) := (ContinuousOn.mul
    (show ContinuousOn (fun s:ℝ=>exp (-(2*B*s))) (Icc 0 T) by fun_prop)
      (((P.continuous_vacuum.sub Q.continuous_vacuum).pow 2).add
        ((P.continuous_pair.sub Q.continuous_pair).pow 2))).neg
  have h (t:ℝ) (u:t∈Ioo 0 T) : HasDerivAt F
      (exp (-(2*B*t))*(2*B*(x t-y t)^2+4*m*y t^2)) t := by
    have dx : HasDerivAt x (B*y t) t := by
      unfold x y;rw [mul_sub]
      exact (P.deriv_vacuum t u).sub (Q.deriv_vacuum t u)
    have dy : HasDerivAt y (B*x t-2*m*y t) t := by
      convert (P.deriv_pair t u).sub (Q.deriv_pair t u) using 1
      unfold x y;ring
    have de := (((hasDerivAt_id' t).const_mul (2*B)).neg.exp)
    convert (de.mul ((dx.pow 2).add (dy.pow 2))).neg using 1
    simp only [Pi.neg_apply,Pi.add_apply,Pi.pow_apply];push_cast;ring
  have mono := UV.OpticalPairVolume.mono_of_rate c h (fun _ _=>by positivity)
  have b := mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have f0 : F 0=0 := by simp [F,x,y,P.vacuum_zero,P.pair_zero,Q.vacuum_zero,Q.pair_zero]
  rw [f0] at b
  have bx : x T^2+y T^2≤0 := nonpos_of_mul_nonpos_right (neg_nonneg.mp b) (exp_pos _)
  have eq : x T=0 := by nlinarith [sq_nonneg (y T)]
  rw [sub_eq_zero.mp eq]
  change frozenVacuum m B T=_
  simp only [frozenVacuum,slotEnergy,mul_comm T _]

def slotFirst (m:ℝ) (a:ℝ→ℝ) (t:ℝ) :=
  ∫ u in (0:ℝ)..t,exp (-(2*m*(t-u)))*a u
def slotSecond (m:ℝ) (a:ℝ→ℝ) (t:ℝ) :=
  ∫ u in (0:ℝ)..t,a u*slotFirst m a u
def slotThird (m:ℝ) (a:ℝ→ℝ) (t:ℝ) :=
  ∫ u in (0:ℝ)..t,exp (-(2*m*(t-u)))*a u*slotSecond m a u

theorem slot_third_bound {T m K:ℝ} (ht:0≤T) (hm:0≤m) (hk:0≤K)
    (a:ℝ→ℝ) (h:∀ t∈Icc 0 T,|a t|≤K) :
    |slotThird m a T - slotFirst m a T*slotSecond m a T|≤2*(T*K)^3 := by
  have core (t u:ℝ) (t₁:t≤T) (v:u∈uIoc 0 t) (t₀:0≤t) : ‖exp (-(2*m*(t-u)))*a u‖≤K := by
    rw [uIoc_of_le t₀] at v
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr v.2))))).trans (h u ⟨v.1.le,v.2.trans t₁⟩)
  have one (t) (v:t∈Icc (0:ℝ) T) : ‖slotFirst m a t‖≤T*K := by
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu=>core t u v.2 hu v.1)
    rw [sub_zero,abs_of_nonneg v.1] at b
    exact b.trans (by nlinarith [v.2])
  have two (t) (v:t∈Icc (0:ℝ) T) : ‖slotSecond m a t‖≤(T*K)^2 := by
    have bd (u:ℝ) (hu:u∈uIoc (0:ℝ) t) : ‖a u*slotFirst m a u‖ ≤ K*(T*K) := by
      rw [uIoc_of_le v.1] at hu
      rw [norm_mul,Real.norm_eq_abs (a u)]
      have w : u∈Icc (0:ℝ) T := ⟨hu.1.le,hu.2.trans v.2⟩
      exact mul_le_mul (h u w) (one u w) (norm_nonneg _) hk
    have b := intervalIntegral.norm_integral_le_of_norm_le_const bd
    rw [sub_zero,abs_of_nonneg v.1] at b
    exact b.trans (by nlinarith only [mul_le_mul_of_nonneg_right v.2 (by positivity : 0≤K*(T*K))])
  have bd (u:ℝ) (hu:u∈uIoc (0:ℝ) T) :
      ‖exp (-(2*m*(T-u)))*a u*slotSecond m a u‖ ≤ K*(T*K)^2 := by
    rw [norm_mul]
    exact mul_le_mul (core T u le_rfl hu ht) (two u (by rw [uIoc_of_le ht] at hu;exact Ioc_subset_Icc_self hu)) (norm_nonneg _) hk
  have b := intervalIntegral.norm_integral_le_of_norm_le_const bd
  rw [sub_zero,abs_of_nonneg ht] at b
  rw [←Real.norm_eq_abs]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add b (mul_le_mul (one T ⟨ht,le_rfl⟩) (two T ⟨ht,le_rfl⟩)
    (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem common_vacuum_cubic {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {L B D:Ω→ℝ} (hl:MemLp L 2 μ) (hb:MemLp B 2 μ) (hd:Integrable D μ)
    (R S:ℝ→ℝ) (r:ContinuousAt R 0) (s:ContinuousAt S 0) :
    let N := fun g:ℝ=>g*(∫ p,B p ∂μ)+g^3*(∫ p,D p+L p*B p ∂μ)+g^4*R g
    let Z := fun g:ℝ=>1+g^2*(∫ p,L p ∂μ)+g^3*S g
    Tendsto (fun g=>(N g/Z g-g*(∫ p,B p ∂μ))/g^3) (𝓝[≠] 0)
      (𝓝 ((∫ p,D p ∂μ)+covariance L B μ)) := by
  intro N Z
  let l := ∫ p,L p ∂μ
  let b := ∫ p,B p ∂μ
  let c := ∫ p,D p+L p*B p ∂μ
  have cz : ContinuousAt Z 0 := by unfold Z;fun_prop
  have z0 : Z 0=1 := by simp [Z]
  have cq : ContinuousAt (fun g=>(c-l*b+g*(R g-S g*b))/Z g) 0 :=
    ContinuousAt.div (by fun_prop) cz (by rw [z0];norm_num)
  have eq : (c-l*b+(0:ℝ)*(R 0-S 0*b))/Z 0=(∫ p,D p ∂μ)+covariance L B μ := by
    rw [zero_mul,add_zero,z0,div_one,covariance_eq_sub hl hb]
    unfold c l b
    have i : Integrable (fun p=>L p*B p) μ := hl.integrable_mul hb
    rw [integral_add hd i]
    simp only [Pi.mul_apply];ring
  rw [←eq]
  apply (cq.continuousWithinAt (s:={(0:ℝ)}ᶜ) |>.tendsto).congr'
  filter_upwards [self_mem_nhdsWithin,
    (cz.eventually (eventually_ne_nhds (show Z 0≠0 by rw [z0];norm_num))).filter_mono nhdsWithin_le_nhds] with g hg gz
  change g≠0 at hg
  change Z g≠0 at gz
  change (c-l*b+g*(R g-S g*b))/Z g=((g*b+g^3*c+g^4*R g)/Z g - g*b)/g^3
  field_simp
  unfold Z l b c
  ring

end UV.ClosedReturn
