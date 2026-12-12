import UV.RadialWardCurvature

/-! Fixed nonzero transfer for the minimal trace-log contact.
The leading term is cubic after taking the absolute integral over
four-balls. We prove the lower bound without a change of routing. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard


theorem exp_difference (a x y r : ℝ) :
    a * (r * (x+y)) * dslope exp 0 (a*(x+y)) * exp (-a*y) =
      r * (exp (a*x)-exp (-a*y)) := by
  have hs : (a*(x+y)) * dslope Real.exp 0 (a*(x+y)) = exp (a*(x+y)) - 1 := by
    simpa using sub_smul_dslope Real.exp 0 (a*(x+y))
  rw [mul_left_comm a r,mul_assoc r,hs,mul_assoc,sub_mul,←exp_add,one_mul,
    show a*(x+y)+ -a*y = a*x by ring]

theorem exponential_limit (a M : ℝ) {P : DiracMomentum} (hp : P ≠ 0)
    (n : UnitVector DiracMomentum) :
    Tendsto (fun q => q.1 * (exp (a * delta M (-P) (base q)) - exp (-a * delta M P (base q))))
      (rays n) (𝓝 (a * (‖P‖^2 - ⟪n.val,P⟫^2) * exp (-a * ⟪n.val,P⟫))) := by
  have hl := directional_difference (-P) M n (neg_ne_zero.mpr hp)
  have hr := directional_difference P M n hp
  rw [inner_neg_right] at hl
  have hz := (hl.add hr).const_mul a
  rw [neg_add_cancel,mul_zero] at hz
  have hd := (continuousAt_dslope_same.mpr (Real.differentiableAt_exp (x := 0))).tendsto.comp hz
  rw [dslope_same,Real.deriv_exp,exp_zero] at hd
  have h := (((curvature_limit M hp n).const_mul a).mul hd).mul (hr.const_mul (-a)).rexp
  rw [mul_one] at h
  refine h.congr fun q => ?_
  let x := delta M (-P) (base q)
  let y := delta M P (base q)
  exact exp_difference a x y q.1

variable {G : Vertex} {a M m e : ℝ} {P : DiracMomentum}

def leading (a e : ℝ) (P v : DiracMomentum) :=
  4*e^2*a*exp (-a*⟪v,P⟫)*(‖P‖^2 - ⟪v,P⟫^2)

theorem combined_limit (hm : 0 < m) (hw : DressedWardCompatible a M m G)
    (e : ℝ) (hp : P ≠ 0) (n : UnitVector DiracMomentum) :
    Tendsto (fun q => q.1 * (combined G a M m e P (base q)).re)
      (rays n) (𝓝 (leading a e P n.val)) := by
  have hl := directional_difference (-P) M n (neg_ne_zero.mpr hp)
  have hr := directional_difference P M n hp
  rw [inner_neg_right] at hl
  have hd := drift_limit m P 0 n
  simp only [add_zero] at hd
  have h := (((exponential_limit a M hp n).sub (hd.mul (hl.const_mul a).rexp)).add
    ((drift_limit m P P n).mul (hr.const_mul (-a)).rexp)).const_mul (4*e^2)
  rw [mul_neg,←neg_mul] at h
  convert h using 1
  · funext q
    simp only [combined_real hm hw,delta]
    ring
  · unfold leading
    congr 1
    ring

theorem contact_obstruction (hm : 0 < m) (hw : DressedWardCompatible a M m G)
    (ha : 0 < a) (he : e ≠ 0) (hp : P ≠ 0) :
    CubicGrowth (fun k => ‖combined G a M m e P k‖) ∧ ¬ Integrable (combined G a M m e P) := by
  obtain ⟨n,hn⟩ := normal_unit P
  have ht := combined_limit hm hw e hp n
  have hh : 0 < leading a e P n.val := by
    simp only [leading,hn,mul_zero,exp_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
    positivity
  have h : CubicGrowth (fun k => ‖combined G a M m e P k‖) := by
    refine growth_of_band (p := 1) (by decide) n (half_pos hh) ?_
    filter_upwards [ht.eventually (Ioi_mem_nhds (half_lt_self hh)),
      tendsto_fst.eventually (eventually_ge_atTop (0:ℝ))] with q hq hq'
    rw [pow_one]
    exact le_trans (le_of_lt hq) (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hq')
  exact ⟨h,fun hi => BallGrowth.diverges (by decide) h hi.norm⟩

end UV.SectorPlane.RadialWard
