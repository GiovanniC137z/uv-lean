import UV.RevisionOSJoint

/-! Deterministic fourth-power estimates for simultaneous source
translations. At equal signs the density vanishes. For opposite signs
the original density is recovered, including its normalization. -/

noncomputable section
namespace UV.CarrierTilt
open MeasureTheory Filter Real Set
open scoped Topology

private def scale (n : ℕ) : ℝ := n+1
private theorem one_le_scale (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  exact le_add_of_nonneg_left (by positivity)

private theorem scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (one_le_scale n)

private theorem error_small {a : ℝ} {z : ℕ → ℝ}
    (h : ∀ n, |z n-scale n*a|≤1/scale n) :
    Tendsto (fun n => z n-scale n*a) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero,Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) h tendsto_one_div_add_atTop_nhds_zero_nat

private theorem scale_limit (x : ℝ) : Tendsto (fun n => x/scale n) atTop (𝓝 0) := by
  simpa only [scale,mul_one_div,mul_zero] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul x

private theorem profile_limit {a : ℝ} {z : ℕ → ℝ}
    (h : ∀ n, |z n-scale n*a|≤1/scale n) :
    Tendsto (fun n => z n/scale n) atTop (𝓝 a) := by
  have k := ((error_small h).mul (scale_limit 1)).add_const a
  rw [zero_mul,zero_add] at k
  refine k.congr fun n => ?_
  field_simp [(scale_pos n).ne']
  ring

private theorem profile_bound {a B z : ℝ} {n : ℕ}
    (ha : 0<a ∧ a≤B) (h : |z-scale n*a|≤1/scale n) :
    |z/scale n| ≤ |B|+1 := by
  have h1 := one_le_scale n
  have hp := scale_pos n
  have u := h.trans ((div_le_one hp).mpr h1)
  rw [abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have k := abs_sub_le z (scale n*a) 0
  simp only [sub_zero] at k
  refine k.trans ?_
  rw [abs_mul,abs_of_pos hp,abs_of_pos ha.1]
  linarith [mul_le_mul_of_nonneg_left (ha.2.trans (le_abs_self _)) hp.le]

private theorem quartic_budget {x y K : ℝ} (h : |x|≤|y|+K) :
    ‖x^4‖≤16*(y^4+K^4) := by
  have ev : Even 4 := by decide
  rw [Real.norm_eq_abs,abs_pow]
  rcases le_total K |y| with k|k
  · have b := pow_le_pow_left₀ (abs_nonneg x) (show |x|≤2*|y| by linarith) 4
    rw [mul_pow,ev.pow_abs y] at b
    linarith [ev.pow_nonneg K]
  · have b := pow_le_pow_left₀ (abs_nonneg x) (show |x|≤2*K by linarith) 4
    rw [mul_pow] at b
    linarith [ev.pow_nonneg y]

private theorem quartic_dominated {ρ : Measure OSFourSpace} [IsFiniteMeasure ρ]
    {Y f : OSFourSpace → ℝ} {F : ℕ → OSFourSpace → ℝ}
    (iY : Integrable (fun x => Y x ^ 4) ρ) (K : ℝ)
    (m : ∀ n, Measurable (F n)) (bd : ∀ n, ∀ᵐ x ∂ρ, |F n x|≤|Y x|+K)
    (lim : ∀ᵐ x ∂ρ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x,(F n x)^4 ∂ρ) atTop (𝓝 (∫ x,(f x)^4 ∂ρ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => 16*(Y x^4+K^4))
    (fun n => ((m n).pow_const 4).aestronglyMeasurable) ((iY.add (integrable_const _)).const_mul _)
  · exact fun n => (bd n).mono fun _ h => quartic_budget h
  · exact lim.mono fun _ h => h.pow 4

/-- A nonzero positive mass of the common profile gives an actual
positive fourth moment. The approximations need only hold almost surely. -/
private theorem profile_mass {ρ : Measure OSFourSpace} [IsFiniteMeasure ρ] [NeZero ρ]
    {d : OSFourSpace → ℝ} {B s : ℝ}
    (md : Measurable d) (hd : ∀ᵐ x ∂ρ, 0<d x ∧ d x≤B) (hs : |s|=1) :
    0 < ∫ x,(s*(d x+d x))^4 ∂ρ := by
  have i : Integrable (fun x => (s*(d x+d x))^4) ρ := by
    apply Integrable.of_bound (C:=(2*|B|)^4) (by fun_prop)
    filter_upwards [hd] with x hx
    rw [Real.norm_eq_abs,abs_pow,abs_mul,hs,one_mul,abs_of_pos (add_pos hx.1 hx.1)]
    exact pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2,le_abs_self B]) 4
  apply (integral_pos_iff_support_of_nonneg (fun _ => by positivity) i).mpr
  have he : Function.support (fun x => (s*(d x+d x))^4) =ᵐ[ρ] univ := by
    filter_upwards [hd] with x hx
    have sp : s≠0 := abs_pos.mp (by rw [hs]; norm_num)
    exact propext (iff_of_true (pow_ne_zero 4 (mul_ne_zero sp (add_pos hx.1 hx.1).ne')) (mem_univ x))
  rw [measure_congr he]
  exact Measure.measure_univ_pos.mpr (NeZero.ne ρ)


/-- Equal translated signs give a diverging quartic action. Opposite
signs cancel in the limit even when the two approximants differ. The
factor s allows simultaneous reversal of both translations. -/
theorem quartic_shift_limits {ρ : Measure OSFourSpace} [IsFiniteMeasure ρ] [NeZero ρ]
    {d Y : OSFourSpace → ℝ} {v w : ℕ → OSFourSpace → ℝ} {B lam s : ℝ}
    (md : Measurable d) (hd : ∀ᵐ x ∂ρ, 0 < d x ∧ d x ≤ B)
    (mY : Measurable Y) (iY : Integrable (fun x => Y x ^ 4) ρ)
    (mv : ∀ n, Measurable (v n)) (mw : ∀ n, Measurable (w n))
    (approx : ∀ n : ℕ, ∀ᵐ x ∂ρ, |v n x - ((n:ℝ)+1)*d x| ≤ 1/((n:ℝ)+1) ∧
      |w n x - ((n:ℝ)+1)*d x| ≤ 1/((n:ℝ)+1))
    (hl : 0 < lam) (hs : |s| = 1) :
    Tendsto (fun n => Real.exp (-lam * (∫ x, (Y x + s*(v n x + w n x))^4 ∂ρ))) atTop (𝓝 0) ∧
    Tendsto (fun n => Real.exp (-lam * (∫ x, (Y x + s*(v n x - w n x))^4 ∂ρ))) atTop
      (𝓝 (Real.exp (-lam * (∫ x, Y x^4 ∂ρ)))) := by
  let A := fun n x => Y x + s*(v n x + w n x)
  have pa : Tendsto (fun n => ∫ x,(A n x/scale n)^4 ∂ρ) atTop
      (𝓝 (∫ x,(s*(d x+d x))^4 ∂ρ)) := by
    apply quartic_dominated iY (|B|+1+(|B|+1))
      (fun n => (mY.add (measurable_const.mul ((mv n).add (mw n)))).div_const _)
    · intro n
      filter_upwards [hd,approx n] with x hx ha
      have hy : |Y x/scale n|≤|Y x| := by
        rw [abs_div,abs_of_pos (scale_pos _)]
        exact div_le_self (abs_nonneg _) (one_le_scale _)
      rw [add_div,mul_div_assoc,add_div]
      apply (abs_add_le ..).trans
      rw [abs_mul,hs,one_mul]
      exact add_le_add hy ((abs_add_le ..).trans
        (add_le_add (profile_bound hx ha.1) (profile_bound hx ha.2)))
    · filter_upwards [ae_all_iff.mpr approx] with x hx
      have pv := profile_limit (a:=d x) (z:=fun n => v n x) (fun n => (hx n).1)
      have pw := profile_limit (a:=d x) (z:=fun n => w n x) (fun n => (hx n).2)
      have lim := (scale_limit (Y x)).add ((pv.add pw).const_mul s)
      rw [zero_add] at lim
      exact lim.congr fun n => by rw [add_div,mul_div_assoc,add_div]
  constructor
  · have u : Tendsto (fun n => scale n ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by decide : 4≠0)).comp
        (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)
    have dvg : Tendsto (fun n => ∫ x,(A n x)^4 ∂ρ) atTop atTop := by
      apply (u.atTop_mul_pos (profile_mass md hd hs) pa).congr
      intro n
      simp_rw [div_pow,integral_div]
      exact mul_div_cancel₀ _ (pow_ne_zero _ (scale_pos n).ne')
    exact tendsto_exp_atBot.comp (dvg.const_mul_atTop_of_neg (neg_neg_of_pos hl))
  · have opp : Tendsto (fun n => ∫ x,(Y x + s*(v n x - w n x))^4 ∂ρ) atTop
        (𝓝 (∫ x,Y x^4 ∂ρ)) := by
      apply quartic_dominated iY 2
        (fun n => mY.add (measurable_const.mul ((mv n).sub (mw n))))
      · intro n
        filter_upwards [approx n] with x ha
        apply (abs_add_le ..).trans
        rw [abs_mul,hs,one_mul]
        apply add_le_add le_rfl
        refine (abs_sub_le _ (scale n*d x) _).trans ?_
        rw [abs_sub_comm (scale n*d x)]
        have hp : 1/scale n≤1 := (div_le_one (scale_pos _)).mpr (one_le_scale _)
        exact (add_le_add (ha.1.trans hp) (ha.2.trans hp)).trans_eq (by norm_num)
      · filter_upwards [ae_all_iff.mpr approx] with x hx
        have pv := error_small (a:=d x) (z:=fun n => v n x) (fun n => (hx n).1)
        have pw := error_small (a:=d x) (z:=fun n => w n x) (fun n => (hx n).2)
        have lim := ((pv.sub pw).const_mul s).const_add (Y x)
        rw [sub_zero,mul_zero,add_zero] at lim
        exact lim.congr fun _ => by rw [sub_sub_sub_cancel_right]
    exact Real.continuous_exp.continuousAt.tendsto.comp (opp.const_mul (-lam))


/-- Spatial integration against the prescribed nonnegative cutoff. -/
def cutoffLaw (χ : OSFourSpace → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (χ x))

theorem cutoff_law_data {χ : OSFourSpace → ℝ} (hc : Continuous χ)
    (hk : HasCompactSupport χ) (hn : ∀ x, 0 ≤ χ x) (hp : ∃ x, 0 < χ x) :
    IsFiniteMeasure (cutoffLaw χ) ∧ NeZero (cutoffLaw χ) ∧
    (∃ D : Set OSFourSpace, IsCompact D ∧ ∀ᵐ x ∂cutoffLaw χ, x ∈ D) ∧
    ∀ Y : OSFourSpace → ℝ, (∫ x, Y x ^ 4 ∂cutoffLaw χ) = ∫ x, χ x * Y x ^ 4 := by
  have i : Integrable χ := hc.integrable_of_hasCompactSupport hk
  have mass : cutoffLaw χ univ = ENNReal.ofReal (∫ x, χ x) := by
    rw [cutoffLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ←ofReal_integral_eq_lintegral_ofReal i (.of_forall hn)]
  refine ⟨⟨mass.trans_lt ENNReal.ofReal_lt_top⟩,⟨Measure.measure_univ_pos.mp ?_⟩,⟨tsupport χ,hk,?_⟩,?_⟩
  · obtain ⟨x,hx⟩ := hp
    rw [mass]
    exact ENNReal.ofReal_pos.mpr (integral_pos_of_integrable_nonneg_nonzero hc i hn hx.ne')
  · apply (ae_withDensity_iff hc.measurable.ennreal_ofReal).mpr
    apply ae_of_all
    intro x hx
    exact subset_closure (show χ x≠0 from fun h => hx (by simp [h]))
  · intro Y
    rw [cutoffLaw,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (hn _)]

end UV.CarrierTilt
