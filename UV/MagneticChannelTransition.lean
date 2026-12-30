import UV.MagneticChannelODE

/-! Weighted integration by parts and strict positivity of the mixed pole
transition from the pair of regular radial equations. -/

noncomputable section
namespace UV.MagneticChannel
open Real MeasureTheory Set

open private positive_inside from UV.LateFinishMixed

def dens (u : ℝ) := (2 / π)*√(1-u^2)

def A (f g : ℝ → ℝ) (u : ℝ) := (2/π)*ρ u * deriv f u*g u

theorem transition {M N κ : ℝ} (hm : 0<M) (hn : 0<N) (hk : 0<κ)
    (f g V : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1) 1))
    (hg : ContinuousOn g (Icc (-1) 1))
    (ha : ContinuousOn (A f g) (Icc (-1) 1)) (hb : ContinuousOn (A g f) (Icc (-1) 1))
    (he : ∀ u ∈ Ioo (-1) 1,0<f u ∧ 0<g u ∧ DifferentiableAt ℝ f u ∧
        DifferentiableAt ℝ g u ∧ DifferentiableAt ℝ (deriv f) u ∧ DifferentiableAt ℝ (deriv g) u ∧
        eqn f V M κ u ∧ eqn g V (-N) κ u) :
    0 < (∫ u in (-1:ℝ)..1,(1-u^2)*(deriv f u*g u/M-f u*deriv g u/N)*dens u)/3 := by
  let p := fun u => f u*g u*dens u
  let U := A f g
  let T := A g f
  have ph : ContinuousOn p (Icc (-1) 1) := (hf.mul hg).mul (by unfold dens;fun_prop)
  have pa : IntervalIntegrable p volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le (by norm_num)])
  have ia : IntervalIntegrable U volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (by norm_num)];exact ha)
  have ib : IntervalIntegrable T volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (by norm_num)];exact hb)
  have hp (u : ℝ) (hu : u∈Ioo (-1) 1) : 0<p u := by
    have hf' := (he u hu).1
    have hg' := (he u hu).2.1
    have : 0<1-u^2 := by nlinarith [hu.1,hu.2]
    unfold p dens
    positivity
  have Hw : (fun u => U u-T u) = fun u => (2/π)*W f g u := by
    ext
    dsimp [U,T,A,W]
    ring
  have H (u : ℝ) (hu : u∈Ioo (-1) 1) :
      HasDerivAt (fun z => U z-T z) (-((M+N)/κ)*(u*p u)) u := by
    obtain ⟨_,_,df,dg,df',dg',ef,eg⟩ := he u hu
    rw [Hw]
    convert (wronskian hu hk df dg df' dg' ef eg).const_mul (2/π) using 1
    unfold p dens
    ring

  have h0 : U (-1)-T (-1)=0 := by norm_num [U,T,A,ρ]
  have h1 : U 1-T 1=0 := by norm_num [U,T,A,ρ]
  have hz : ContinuousOn (fun u => U u-T u) (Icc (-1) 1) := ha.sub hb
  have ix : IntervalIntegrable (fun u => u*p u) volume (-1) 1 :=
    pa.continuousOn_mul continuousOn_id
  have zy := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (-1:ℝ)≤1 by norm_num) hz H (ix.const_mul (-((M+N)/κ)))
  rw [intervalIntegral.integral_const_mul,h0,h1,sub_zero,mul_eq_zero,or_iff_right
    (by exact neg_ne_zero.mpr (by positivity))] at zy
  let P := fun u => (2/π)*ρ u*f u*g u
  have hp' : ContinuousOn P (Icc (-1) 1) :=
    ((continuousOn_const.mul (show ContinuousOn ρ _ from by unfold ρ; fun_prop)).mul hf).mul hg
  have hs (u : ℝ) (hu : u∈Ioo (-1) 1) :
      HasDerivAt P (U u+T u-3*(u*p u)) u := by
    obtain ⟨_,_,df,dg,_⟩ := he u hu
    convert (((rho_deriv hu).const_mul (2/π)).mul df.hasDerivAt).mul dg.hasDerivAt using 1
    simp only [U,T,A,p,dens,ρ,Pi.mul_apply]
    ring
  have symm := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (-1:ℝ)≤1 by norm_num) hp' hs ((ia.add ib).sub (ix.const_mul 3))
  rw [intervalIntegral.integral_sub (ia.add ib) (ix.const_mul 3),intervalIntegral.integral_const_mul,
    zy,mul_zero,sub_zero,show P 1=0 by norm_num [P,ρ],show P (-1)=0 by norm_num [P,ρ],
    sub_zero] at symm
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=-1) (b:=1) (u:=fun u : ℝ => u) (u':=fun _ => 1) continuousOn_id
    (by rw [uIcc_of_le (by norm_num)]; exact hz)
    (fun x _ => hasDerivAt_id' x)
    (by rw [min_eq_left (by norm_num),max_eq_right (by norm_num)]; exact H)
    intervalIntegrable_const (ix.const_mul (-((M+N)/κ)))
  have hR := positive_inside _ (pa.continuousOn_mul (g:=fun x => x^2) (by fun_prop))
    (fun u hu => mul_nonneg (sq_nonneg _) (hp _ hu).le)
    (fun u hu => mul_pos (sq_pos_of_pos hu.1) (hp u ⟨by linarith [hu.1],hu.2⟩))
  have point (u : ℝ) : u * (-((M+N)/κ) * (u*p u)) = -((M+N)/κ)*(u^2*p u) := by ring
  simp only [point,intervalIntegral.integral_const_mul,h1,h0,mul_zero,zero_sub,sub_zero,one_mul,
    intervalIntegral.integral_sub ia ib] at h
  rw [intervalIntegral.integral_add ia ib] at symm
  have hp0 : 0 < (M+N)/κ * (∫ u in (-1:ℝ)..1,u^2*p u) := mul_pos (by positivity) hR
  have hp1 : 0 < ∫ u in (-1:ℝ)..1, U u := by linarith
  have hp2 : (∫ u in (-1:ℝ)..1, T u)<0 := by linarith
  have eq (u : ℝ) : (1-u^2)*(deriv f u*g u/M-f u*deriv g u/N)*dens u = U u/M-T u/N := by
    simp only [U,T,A,dens,ρ]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_sub (ia.div_const M) (ib.div_const N),
    intervalIntegral.integral_div,intervalIntegral.integral_div]
  exact div_pos (sub_pos.mpr ((div_neg_of_neg_of_pos hp2 hn).trans (div_pos hp1 hm))) (by norm_num)

end UV.MagneticChannel
