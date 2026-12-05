import UV.DiracDensityAlgebra

/-! The charge-density commutator on p=k along any fixed spatial unit
direction, for the actual decaying crossed pair mark. -/
noncomputable section
namespace UV.DiracTransfer
open UV.SectorPlane UV.FurtherOptical Real Filter
open scoped Topology RealInnerProductSpace

private theorem hard_pair_mark {m L : ℝ} (hm : 0<m) (hL : 0<L) :
    Tendsto (fun s : ℝ => lightMark L m (-s)) atTop (𝓝 0) := by
  have large : Tendsto (fun s : ℝ => -s*(1+-s/(4*m^2))) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (8*m^2)] with s hs
    have pos : 0≤s := (by positivity : 0≤8*m^2).trans hs
    have h : 2≤s/(4*m^2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    change s≤-s*(1+-s/(4*m^2))
    rw [neg_div]
    nlinarith only [mul_nonneg pos (sub_nonneg.mpr h)]
  have root : Tendsto sqrt atTop atTop := by
    rw [show sqrt=(fun x : ℝ => x^(1/2:ℝ)) from funext sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  exact ballMark_vanishes.comp ((root.comp large).const_mul_atTop hL)

private theorem mass_expand (m : ℝ) (k p : Spatial) :
    pairMass m k p=2*(m^2+energy m k*energy m p+⟪k,p⟫) := by
  simp only [pairMass,norm_sub_sq_real,add_sq,energy_sq]; ring

private theorem ray_inner (n : UnitVector Spatial) (r t : ℝ) :
    ⟪r • n.val,t • n.val⟫=r*t := by
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,n.property,
    one_pow,mul_one]
  ring

private theorem ray_energy {m c : ℝ} (hc : 0≤c) (n : UnitVector Spatial) :
    Tendsto (fun t:ℝ => energy m ((c*t) • n.val)/t) atTop (𝓝 c) := by
  have lim := (tendsto_inv_atTop_zero : Tendsto (fun t:ℝ => t⁻¹) atTop (𝓝 0)).const_mul m
  have h := ((lim.pow 2).add_const (c^2)).sqrt
  apply (show Tendsto (fun t:ℝ => sqrt ((m*t⁻¹)^2+c^2)) atTop (𝓝 c) from by simpa [sqrt_sq hc] using h).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold energy
  rw [show sqrt (m^2+‖(c*t) • n.val‖^2)/t=sqrt ((m^2+‖(c*t) • n.val‖^2)/t^2) by
    rw [sqrt_div (by positivity),sqrt_sq ht.le]]
  congr 1
  rw [norm_smul,n.property,mul_one,Real.norm_eq_abs,sq_abs]
  field_simp

/-- At p=k the scalar multiplying the positive-energy projection approaches
one half. At p=0 this scalar is zero for every opposite transfer. -/
theorem boost_half {m L : ℝ} (hm : 0<m) (hL : 0<L) (n : UnitVector Spatial) :
    Tendsto (fun t : ℝ => let p:=t • n.val
      loss L m (p-p) p-loss L m (p+p) p) atTop (𝓝 (1/2)) := by
  let p := fun t : ℝ => t • n.val
  have add (t : ℝ) : p t+p t=(2*t) • n.val := by dsimp [p]; rw [←add_smul,two_mul]
  have E : Tendsto (fun t : ℝ => energy m (p t)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have h := energy_sq m (p t)
    dsimp [p] at h; rw [norm_smul,n.property,mul_one,Real.norm_of_nonneg ht] at h
    change t≤energy m (p t)
    apply (sq_le_sq₀ ht (energy_pos hm (p t)).le).mp
    change energy m (p t)^2=_ at h
    linarith only [h,sq_nonneg m]
  have rest (t : ℝ) : pairMass m 0 (p t)=2*m^2+2*m*energy m (p t) := by
    rw [mass_expand,inner_zero_left]; simp [energy,Real.sqrt_sq hm.le]; ring
  have toprest : Tendsto (fun t => pairMass m 0 (p t)) atTop atTop := by
    simp_rw [rest]
    exact tendsto_atTop_add_const_left _ _ (E.const_mul_atTop (by positivity))
  have topforward : Tendsto (fun t => pairMass m (p t+p t) (p t)) atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁:=fun t:ℝ => t^2) _ (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
    filter_upwards with t
    rw [mass_expand,add,show ⟪(2*t) • n.val,p t⟫=2*t*t from ray_inner n _ _]
    nlinarith only [sq_nonneg t,sq_nonneg m,mul_nonneg (energy_pos hm ((2*t) • n.val)).le (energy_pos hm (p t)).le]
  have a := (hard_pair_mark hm hL).comp toprest
  have b := (hard_pair_mark hm hL).comp topforward
  have rest_spin : Tendsto (fun t => (m^2+⟪(0:Spatial),p t⟫)/(energy m 0*energy m (p t))) atTop (𝓝 0) := by
    have lm : Tendsto (fun t => m*(energy m (p t))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp E).const_mul m
    apply lm.congr
    intro t
    rw [inner_zero_left,add_zero,show energy m 0=m from by simp [energy,Real.sqrt_sq hm.le]]
    field_simp
  have Eone : Tendsto (fun t => energy m (p t)/t) atTop (𝓝 1) := by simpa [p] using ray_energy (m:=m) zero_le_one n
  have Etwo := ray_energy (m:=m) (by norm_num : (0:ℝ)≤2) n
  have inv := (tendsto_inv_atTop_zero : Tendsto (fun t:ℝ => t⁻¹) atTop (𝓝 0)).const_mul m
  have fwd_spin : Tendsto (fun t => (m^2+⟪p t+p t,p t⟫)/(energy m (p t+p t)*energy m (p t))) atTop (𝓝 1) := by
    have h := (((inv.pow 2).add_const 2).div (Etwo.mul Eone) (by norm_num))
    apply (show Tendsto (fun t : ℝ => ((m*t⁻¹)^2+2)/((energy m ((2*t) • n.val)/t)*(energy m (p t)/t))) atTop (𝓝 1) from by simpa using h).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [add,show ⟪(2*t) • n.val,p t⟫=2*t*t from ray_inner n _ _]
    field_simp
  have loss_lim {a b : ℝ→ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 c)) :
      Tendsto (fun t => ((1-a t^2)/2)*(1-b t)) atTop (𝓝 ((1-c)/2)) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),sub_zero,div_eq_mul_inv,one_mul,
      mul_comm (2:ℝ)⁻¹ (1-c)] using
      ((((tendsto_const_nhds (x:=(1:ℝ))).sub (ha.pow 2)).div_const 2).mul
        ((tendsto_const_nhds (x:=(1:ℝ))).sub hb))
  simpa [Function.comp_def,loss,pairAmplitude,p] using (loss_lim a rest_spin).sub (loss_lim b fwd_spin)

theorem rest_commutator (L m : ℝ) (k : Spatial) :
    loss L m (0-k) 0-loss L m (0+k) 0=0 := by
  simp [loss,pairAmplitude,pairMass,energy]

end UV.DiracTransfer
