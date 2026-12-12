import UV.HeatLinkChargeResolvent

/-! Real-charge continuity for the Maxwell expectation with arbitrary
integrable insertions, including every photon-amplitude derivative. -/
noncomputable section
open MeasureTheory Real UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkDeterminant
open UV.HeatLinkProbe UV.ResumeCurvatureDistributions UV.ExtendCurvaturePotential
namespace UV.HeatLinkMaxwell
variable {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace periodBasis))
  {a m : ℝ} (ha : 0<a) (hm : 0<m) (s : ℝ)
  {n : ℕ} (v w : Fin n → SpinSpace periodBasis) (φ : Fin 4 → SchwartzTest)

theorem normalized_charge_continuous {J : Sample → ℂ} (hj : Integrable J (commonGaussian 4)) :
    Continuous (fun e => ∫ X, fixedCoefficient d ha hm s e v w X * J X ∂commonGaussian 4) := by
  let B := exp ((periodSquare periodBasis a).toReal/(2*m^2))
  let L := ∏ i, (‖v i‖*(m⁻¹*‖w i‖))
  simp only [fixedCoefficient,div_mul_eq_mul_div,integral_div]
  refine Continuous.div ?_ (Complex.continuous_ofReal.comp (fixed_partition_continuous d ha hm s))
    (fun e => Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (fixed_partition d ha hm s e).2.1).ne')
  apply continuous_of_dominated (bound:=fun X => B*L*‖J X‖)
    (fun e => (fixed_minor_integrable d ha hm s e v w hj).aestronglyMeasurable) _
    (hj.norm.const_mul (B*L))
  · filter_upwards with X
    exact ((Complex.continuous_ofReal.comp (fixed_vacuum_continuous periodBasis ha m
      (field_smooth s ha X).continuous d)).mul (open_minor_continuous ha hm
        (field_smooth s ha X).continuous (field_periodic s a X) v w)).mul continuous_const
  · intro e
    filter_upwards with X
    have h := fixed_bounds d ha hm s e X
    simp only [fixedMinor,norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans h.1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h.2
      (open_minor_bound ha hm e (field_smooth s ha X).continuous (field_periodic s a X) v w)
      (norm_nonneg _) (exp_pos _).le) (norm_nonneg _)

theorem photon_moment_integrable (k : ℕ) (t : ℂ) :
    Integrable (fun X => (photonProbe φ X : ℂ)^k * Complex.exp (t * (photonProbe φ X : ℂ)))
      (commonGaussian 4) := by
  have h := Complex.continuous_ofReal.measurable.comp (probe_measurable φ)
  apply ((gaussian_exp_abs (probe_measurable φ) (photon_probe_law φ) (‖t‖+1)).const_mul
    (k.factorial:ℝ)).mono' (((h.pow_const k).mul
      (Complex.continuous_exp.measurable.comp (h.const_mul t))).aestronglyMeasurable)
  filter_upwards with X
  let x := photonProbe φ X
  have hp : |x|^k ≤ (k.factorial:ℝ)*exp |x| := by
    simpa only [mul_comm] using (div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos :
      (0:ℝ)<k.factorial)).mp (Real.pow_div_factorial_le_exp _ (abs_nonneg x) k)
  have ht : (t*(x:ℂ)).re ≤ ‖t‖*|x| :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs])
  simp only [Function.comp_apply,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  refine (mul_le_mul hp (exp_le_exp.mpr ht) (exp_pos _).le (by positivity)).trans_eq ?_
  rw [add_mul,one_mul,exp_add]
  dsimp [x]
  ring

theorem photon_derivatives_charge_continuous (k : ℕ) (t : ℂ) :
    Continuous (fun e => iteratedDeriv k (fixedSource d ha hm s e v w φ) t) := by
  have h := normalized_charge_continuous d ha hm s v w (photon_moment_integrable φ k t)
  apply h.congr
  intro e
  rw [(fixed_source_entire d ha hm s e v w φ).2 k]
  simp only [marked,mul_assoc]

theorem fixed_source_charge_continuous (t : ℂ) :
    Continuous (fun e => fixedSource d ha hm s e v w φ t) := by
  simpa using photon_derivatives_charge_continuous d ha hm s v w φ 0 t

end UV.HeatLinkMaxwell
