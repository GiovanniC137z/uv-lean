import UV.RadialWardSlope

/-! The rescaled contraction has a positive joint limit at every
perpendicular unit direction. Directional neighborhoods in the ambient
four-space can therefore be used directly for the absolute integral. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

abbrev Ray := ℝ × DiracMomentum
def base (q : Ray) := q.1 • q.2
def rays (n : UnitVector DiracMomentum) : Filter Ray := atTop ×ˢ 𝓝 n.val

theorem radial_asymptotics (P : DiracMomentum) (m : ℝ) (n : UnitVector DiracMomentum) :
    Tendsto (fun q => energy m (base q + P) / q.1) (rays n) (𝓝 1) := by
  have hv : Tendsto (fun q : Ray => q.2) (rays n) (𝓝 n.val) := tendsto_snd
  have hi : Tendsto (fun q : Ray => q.1⁻¹) (rays n) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_fst
  have hw : Tendsto (fun q : Ray => q.2 + q.1⁻¹ • P) (rays n) (𝓝 n.val) := by
    simpa using hv.add (hi.smul tendsto_const_nhds)
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp
    ((hw.norm.pow 2).add ((hi.const_mul m).pow 2))
  simp only [n.property,one_pow,mul_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ))] with q hq
  rw [base,←scaled_shift_identity hq,energy,momentumRoot_scale hq,mul_div_cancel_left₀ _ hq.ne']
  rfl

theorem radius_asymptotics (P : DiracMomentum) (n : UnitVector DiracMomentum) :
    Tendsto (fun q => ‖base q + P‖ / q.1) (rays n) (𝓝 1) := by
  simpa [energy] using radial_asymptotics P 0 n

theorem directional_difference (P : DiracMomentum) (m : ℝ) (n : UnitVector DiracMomentum)
    (hp : P ≠ 0) :
    Tendsto (fun q => energy m (base q + P) - energy m (base q)) (rays n) (𝓝 ⟪n.val,P⟫) := by
  have hv : Tendsto (fun q : Ray => q.2) (rays n) (𝓝 n.val) := tendsto_snd
  have hi : Tendsto (fun q : Ray => q.1⁻¹) (rays n) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_fst
  have ht : Tendsto (fun q : Ray => ⟪q.2,P⟫) (rays n) (𝓝 ⟪n.val,P⟫) :=
    hv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := P))
  have h₀ := radial_asymptotics 0 m n
  simp only [add_zero] at h₀
  have h := ((ht.const_mul 2).add (hi.const_mul (‖P‖^2))).div
    ((radial_asymptotics P m n).add h₀) (by norm_num)
  rw [show (2*⟪n.val,P⟫ + ‖P‖^2*0)/(1+1) = ⟪n.val,P⟫ by ring] at h
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ))] with q hq
  rw [Pi.div_apply,base,energy,energy,momentumRoot_difference_scaled m hp hq,
    ←scaled_shift_identity hq,momentumRoot_scale hq,momentumRoot_scale hq,
    mul_div_cancel_left₀ _ hq.ne',mul_div_cancel_left₀ _ hq.ne']
  rfl

theorem transverse_difference (P : DiracMomentum) (m : ℝ) (n : UnitVector DiracMomentum)
    (hn : ⟪n.val,P⟫ = 0) (hp : P ≠ 0) :
    Tendsto (fun q => energy m (base q + P) - energy m (base q)) (rays n) (𝓝 0) := by
  simpa only [hn] using directional_difference P m n hp

theorem angle_limit (P : DiracMomentum) {m : ℝ} (hm : 0 < m) (n : UnitVector DiracMomentum)
    (hn : ⟪n.val,P⟫ = 0) (hp : P ≠ 0) :
    Tendsto (fun q => q.1^2 * (1-angle m (base q) (base q+P))) (rays n) (𝓝 (‖P‖^2/2)) := by
  have h₀ := radial_asymptotics 0 m n
  simp only [add_zero] at h₀
  have h := (tendsto_const_nhds (x := ‖P‖^2) |>.sub ((transverse_difference P m n hn hp).pow 2)).div
    ((h₀.const_mul 2).mul (radial_asymptotics P m n)) (by norm_num)
  simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero,mul_one] at h
  refine h.congr fun q => ?_
  rw [Pi.div_apply,angle_deficit hm]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem transverse_limit {F : ℝ → ℝ} {G : Vertex} {m b : ℝ}
    (hw : Compatible F m G) (hm : 0 < m) (hb : 0 < b)
    (hf : ∀ t, 0 < t → 0 < F t) (hs : TailSlope (potential F m b))
    (e : ℝ) {P : DiracMomentum} (hp : P ≠ 0)
    (n : UnitVector DiracMomentum) (hn : ⟪n.val,P⟫ = 0) :
    Tendsto (fun q => q.1^2 * (probe F m e G P (base q) (base q+P)).re)
      (rays n) (𝓝 (4*e^2*‖P‖^2)) := by
  have hr : Tendsto (fun q : Ray => q.1) (rays n) atTop := tendsto_fst
  have hx := radius_asymptotics 0 n
  simp only [add_zero] at hx
  have hy := radius_asymptotics P n
  have hd : Tendsto (fun q => ‖base q + P‖ - ‖base q‖) (rays n) (𝓝 0) := by
    simpa [energy] using transverse_difference P 0 n hn hp
  have he := cosh_error hr (slope_error hs hr hx hy hd)
  have hl := angle_limit P hm n hn hp
  have ha : Tendsto (fun q => angle m (base q) (base q+P)) (rays n) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (((tendsto_inv_atTop_zero.comp hr).pow 2).mul hl))
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with q hq
    simp only [Function.comp_apply,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 hq.ne'),sub_sub_cancel]
  have h := (hl.sub (ha.mul he)).const_mul (8*e^2)
  rw [show 8*e^2*(‖P‖^2/2 - 1*0) = 4*e^2*‖P‖^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually (Ioi_mem_nhds zero_lt_one),
    hy.eventually (Ioi_mem_nhds zero_lt_one),hr.eventually (eventually_gt_atTop 0)] with q hq hq' hr'
  have hx' : 0 < ‖base q‖ := by simpa using (lt_div_iff₀ hr').mp hq
  have hy' : 0 < ‖base q+P‖ := by simpa using (lt_div_iff₀ hr').mp hq'
  have hw' := cosine_probe hw hm hb (norm_pos_iff.mp hx') (norm_pos_iff.mp hy')
    (hf _ (by positivity)) (hf _ (by positivity)) e
  rw [add_sub_cancel_left] at hw'
  rw [hw',Complex.ofReal_re]
  ring

end UV.SectorPlane.RadialWard
