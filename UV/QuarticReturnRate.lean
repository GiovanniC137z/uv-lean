import UV.QuarticReturnLaplace

/-! Short-visit rate for the normalized lowest state at a nonzero signed
angular charge on the fixed-slope quartic surface. -/
noncomputable section
open Filter MeasureTheory Real Set UV.HeatLinkGround
open scoped Topology
namespace UV.QuarticReturn
open private mass integrand from UV.QuarticReturnLaplace

/-- Equation g5N-rate, including the full proper-time return normalization
and the coefficient fixed by the integer angular frequency. -/
theorem ground_return_rate (J : Charge) :
    let u := (lowest (d:=4) (by norm_num) J).u
    Tendsto (fun L : ℝ => L^(3/5:ℝ)*log (L*returnDensity u L)) (𝓝[>] (0:ℝ))
      (𝓝 (-(5/3:ℝ)*(charge J)^(2/5:ℝ))) := by
  intro u
  let q := charge J
  let a := q^(1/5:ℝ)
  have qp : 0<q := zero_lt_one.trans_le (charge_ge_one J)
  have ap : 0<a := Real.rpow_pos_of_pos qp _
  have root (y : ℝ) (hy : 0<y) : (y^(1/5:ℝ))^5=y := by
    rw [←Real.rpow_mul_natCast hy.le]; norm_num
  have fifth : a^5=q := root q qp
  have square : a^2=q^(2/5:ℝ) := by
    dsimp only [a]; rw [←Real.rpow_mul_natCast qp.le]; norm_num
  obtain ⟨A,B,hA,hB,cap⟩ := lowest_density (d:=4) (by norm_num) J
  have localBounds : ∀ᶠ r in 𝓝[>] (0:ℝ),
      A*r^4*exp (-(2*a^5)/(3*r^3))≤u r^2 ∧
      u r^2≤B*r^4*exp (-(2*a^5)/(3*r^3)) := by
    filter_upwards [cap,self_mem_nhdsWithin] with r H hr
    change 0<r at hr
    rw [fifth]
    change _≤u r^2 ∧ u r^2≤_ at H
    norm_num only [show (4:ℝ)-1=3 by norm_num, Real.rpow_ofNat,Real.rpow_neg hr.le] at H
    have ex : -(2*q/3)*(r^3)⁻¹= -(2*q)/(3*r^3) := by ring
    simpa only [q,ex,mul_assoc] using H
  obtain ⟨s,hs,win⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp localBounds
  change 0<s at hs
  have hc : Continuous u := (lowest (d:=4) (by norm_num) J).continuous
  obtain ⟨U,hU⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
  let B' := max B (U^2*exp ((2*a^5)/(3*s^3)))
  have bp : 0<B' := hB.trans_le (le_max_left ..)
  have upper (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) : u r^2≤B'*exp (-(2*a^5)/(3*r^3)) := by
    by_cases small : r≤s
    · have hh := (win (show r∈Ioc (0:ℝ) s from ⟨hr.1,small⟩)).2
      exact hh.trans (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right hB.le (pow_le_one₀ hr.1.le hr.2)).trans (le_max_left ..)) (exp_pos _).le)
    · have hu := hU r (show r∈Icc (0:ℝ) 1 from ⟨hr.1.le,hr.2⟩)
      rw [Real.norm_eq_abs] at hu
      have us : u r^2≤U^2 := by nlinarith only [sq_abs (u r),pow_le_pow_left₀ (abs_nonneg _) hu 2]
      have h : 1≤exp ((2*a^5)/(3*s^3))*exp (-(2*a^5)/(3*r^3)) := by
        rw [←exp_add,one_le_exp_iff,neg_div]
        have H := div_le_div_of_nonneg_left (show 0≤2*a^5 by positivity) (show 0<3*s^3 by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le (le_of_not_ge small) 3) (by norm_num : 0≤(3:ℝ)))
        linarith
      exact us.trans ((le_mul_of_one_le_right (sq_nonneg _) h).trans (by
        rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le))
  have lim := scaled_rate hc ap hA bp hs (fun r hr => (win hr).1) upper
  have changeScale : Tendsto (fun L : ℝ => L^(1/5:ℝ)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have h : ContinuousAt (fun L : ℝ => L^(1/5:ℝ)) 0 := Real.continuousAt_rpow_const _ _ (.inr (by norm_num))
      simpa only [Real.zero_rpow (by norm_num : (1/5:ℝ)≠0)] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with L hL
      exact Real.rpow_pos_of_pos (show 0<L from hL) _
  have target : -(5*a^2/3)=-(5/3:ℝ)*q^(2/5:ℝ) := by rw [square]; ring
  rw [←target]
  apply (lim.comp changeScale).congr'
  filter_upwards [self_mem_nhdsWithin] with L hL
  change 0<L at hL
  have cube : (L^(1/5:ℝ))^3=L^(3/5:ℝ) := by rw [←Real.rpow_mul_natCast hL.le]; norm_num
  simp only [Function.comp_apply,cube,mass,integrand,root L hL,returnDensity]
  congr 2
  field_simp

end UV.QuarticReturn
