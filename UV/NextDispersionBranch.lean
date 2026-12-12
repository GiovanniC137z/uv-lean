import UV.NextDispersionMark

/-! The small positive-rate solution is locally unique. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace UV.DispersionNodes

def returnAt (h : ℝ → ℝ) (μ : ℝ) :=
  ∫ t in Ioi (0:ℝ), exp (-μ*t)*h t

/-- An explicit local monotonicity interval from the two mass-weighted return
moments. Only the physical half-line of nonnegative rates is used. -/
theorem oddMoment_branch {h : ℝ → ℝ} {m : ℝ}
    (hn : ∀ t : ℝ, 0 < t → 0 ≤ h t)
    (hi : IntegrableOn (fun t => exp (-m*t)*h t) (Ioi (0:ℝ)))
    (hi' : IntegrableOn (fun t => t*(exp (-m*t)*h t)) (Ioi (0:ℝ)))
    (hk : 0 < returnAt h m) :
    HasDerivWithinAt (oddMoment h m) (2*returnAt h m) (Ici m) m ∧
    ∃ u > m, StrictMonoOn (oddMoment h m) (Icc m u) := by
  let g := fun a t => exp (-a*t)*h t
  have hm (a : ℝ) : AEStronglyMeasurable (g a) (volume.restrict (Ioi (0:ℝ))) := by
    have hh := (show Measurable (fun t : ℝ => exp (-a*t)/exp (-m*t)) by
      fun_prop).aestronglyMeasurable.mul hi.aestronglyMeasurable
    apply hh.congr
    filter_upwards with t
    dsimp [g]
    field_simp
  have hb (a : ℝ) (ha : m ≤ a) :
      ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖g a t‖ ≤ g m t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    unfold g
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hn _ ht'))]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) (hn _ ht')
  have hc : ContinuousOn (returnAt h) (Ici m) := by
    apply continuousOn_of_dominated (F:=g) (fun a _ => hm a) hb hi
    exact .of_forall fun t => by unfold g; fun_prop
  constructor
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    apply (((hc m (by simp)).tendsto.mono_left
      (nhdsWithin_mono m diff_subset)).const_mul 2).congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hne : a ≠ m := ha.2
    rw [slope_def_field]
    simp only [oddMoment,returnAt, sub_self,mul_zero,zero_mul,sub_zero]
    field_simp [sub_ne_zero.mpr hne]
  let c := ∫ t in Ioi (0:ℝ), t*g m t
  have hc0 : 0 ≤ c := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg ht.le (mul_nonneg (exp_pos _).le (hn _ ht))
  have hdiff (a b : ℝ) (ha : m ≤ a) (hab : a ≤ b) :
      returnAt h a - returnAt h b ≤ (b-a)*c := by
    unfold c returnAt
    have ia := hi.mono' (hm a) (hb a ha)
    have ib := hi.mono' (hm b) (hb b (ha.trans hab))
    rw [← integral_sub ia ib,← integral_const_mul]
    apply integral_mono_ae (ia.sub ib) (hi'.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hel := mul_le_mul_of_nonneg_left (add_one_le_exp ((a-b)*t)) (exp_pos (-a*t)).le
    rw [← exp_add,show -a*t+(a-b)*t = -b*t by ring] at hel
    have hev := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (show -a*t ≤ -m*t by nlinarith)) (mul_nonneg (sub_nonneg.mpr hab) ht'.le)
    simp only [Pi.sub_apply,g,← sub_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (hn _ ht')
  let δ := returnAt h m/(4*(1+c))
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * (4*(1+c)) = returnAt h m := div_mul_cancel₀ _ (by positivity)
  refine ⟨m+δ,by linarith,?_⟩
  intro a ha b hb' hab
  have h1 := hdiff m b le_rfl hb'.1
  have h2 := hdiff a b ha.1 hab.le
  have h3 : (a-m)*c < returnAt h b := by
    nlinarith [mul_le_mul_of_nonneg_right ha.2 hc0, mul_le_mul_of_nonneg_right hb'.2 hc0]
  change 2*(a-m)*returnAt h a < 2*(b-m)*returnAt h b
  nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha.1),
    mul_lt_mul_of_pos_left h3 (sub_pos.mpr hab)]

theorem oddMoment_local_unique {h : ℝ → ℝ} {m : ℝ}
    (hn : ∀ t : ℝ, 0 < t → 0 ≤ h t)
    (hi : IntegrableOn (fun t => exp (-m*t)*h t) (Ioi (0:ℝ)))
    (hi' : IntegrableOn (fun t => t*(exp (-m*t)*h t)) (Ioi (0:ℝ)))
    (hj : IntegrableOn (fun t => exp (-m*t)*h t/t) (Ioi (0:ℝ)))
    (hk : 0 < returnAt h m) :
    ∃ u > m, ∃ ε > (0:ℝ), ∀ M ∈ Icc 0 ε,
      ∃! a, a ∈ Icc m u ∧ oddMoment h m a = M := by
  obtain ⟨u,hu,hmono⟩ := (oddMoment_branch hn hi hi' hk).2
  have hc := (oddMoment_analytic hn hj).2.1
  have h0 : oddMoment h m m = 0 := by simp [oddMoment]
  have hpos := hmono (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu
  rw [h0] at hpos
  refine ⟨u,hu,_,hpos,fun M hM => ?_⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hu.le (hc.mono Icc_subset_Ici_self)
    (show M ∈ Icc (oddMoment h m m) (oddMoment h m u) from h0.symm ▸ hM)
  exact ⟨a,⟨ha,he⟩,fun b hb => hmono.injOn hb.1 ha (hb.2.trans he.symm)⟩

end UV.DispersionNodes
