import UV.ChordMaxwellMoments

/-! Uniform Maxwell Fourier bounds on the locked torus, using the
same common sample and the transverse projections on unit axes. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes
open scoped Topology Classical ContDiff
namespace UV.HeatLinkMaxwell

attribute [local instance] Measure.Subtype.measureSpace

theorem field_joint_scale (s : ℝ) {d : ℝ} (hd : 0 < d) :
    Measurable (fun p : (DepthPoint × Sample) × OSFourSpace =>
      field s (d*p.1.1.val) p.1.2 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp
  exact measurable_pi_lambda _ fun i => (measurable_const (a := s)).mul
    (component_parameter ((measurable_subtype_coe.comp measurable_fst.fst).const_mul d)
      (fun p => mul_pos hd p.1.1.property.1) measurable_fst.snd measurable_snd (osAxis i))

private def chordK (d : ℝ) := 8 * (Nat.factorial 12:ℝ) / d^12

private theorem chordK_nonneg (d : ℝ) : 0 ≤ chordK d := by
  unfold chordK
  positivity

private theorem chord_poly {d r : ℝ} (hd : 0 < d) (hr : 0 < r) {n : ℕ} (hn : n ≤ 6)
    (k : MeanZeroMode) :
    latticeFrequency k ^ n * exp (-(d*r)*latticeFrequency k) ≤
      (chordK d * (r⁻¹)^12)*rawRegularization k := by
  let x := latticeFrequency k
  have hx : 1 ≤ x :=
    (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (latticeHeight_ne_zero k.2))).trans
      (latticeHeight_le_latticeFrequency k)
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have h₁ : (1+x^2)^3 ≤ 8*x^6 := by
    calc
      _ ≤ (2*x^2)^3 := pow_le_pow_left₀ (by positivity)
        (by nlinarith [one_le_pow₀ hx (n := 2)]) _
      _ = _ := by ring
  change x^n*exp (-(d*r)*x) ≤ (chordK d*(r⁻¹)^12)*((1+x^2)^3)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (x^6*exp (-(d*r)*x))*(8*x^6) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx hn)
        (exp_pos _).le) h₁ (by positivity) (by positivity)
    _ = 8*(x^12*exp (-(d*r*x))) := by rw [neg_mul]; ring
    _ ≤ 8*((Nat.factorial 12:ℝ)/(d*r)^12) :=
      mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le (mul_pos hd hr) hx' 12) (by norm_num)
    _ = _ := by rw [chordK, mul_pow, inv_pow]; ring

private def chordMode (X : Sample) (k : MeanZeroMode) :=
  ∑ a : Fin 4, rawWeight (sample X) (slot k a)

private theorem chordMode_sum (X : Sample) :
    Summable (chordMode X) ∧ ∑' k, chordMode X k ≤ 4 * chordSize X := by
  let w := rawWeight (sample X)
  have he (a : Fin 4) : Function.Injective (fun k => slot k a) :=
    fun _ _ h => congrArg (fun i : ModeSlot 4 => i.1) h
  have hs (a : Fin 4) : Summable (fun k => w (slot k a)) :=
    (sample_summable X).comp_injective (he a)
  have hn (i : ModeSlot 4) : 0 ≤ w i :=
    mul_nonneg (rawRegularization_nonneg i.1) (abs_nonneg _)
  refine ⟨summable_sum (s := Finset.univ) (fun a _ => hs a), ?_⟩
  unfold chordMode
  rw [Summable.tsum_finsetSum (fun a _ => hs a)]
  calc
    _ ≤ ∑ _ : Fin 4, chordSize X := by
      apply Finset.sum_le_sum; intro a _
      exact (Summable.tsum_le_tsum_of_inj _ (he a) (fun i _ => hn i) (fun _ => le_rfl)
        (hs a) (sample_summable X)).trans (le_add_of_nonneg_left zero_le_one)
    _ = _ := by simp

private theorem chord_one {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (u : UnitVector OSFourSpace)
    (X : Sample) {n : ℕ} (hn : n ≤ 6) (k : MeanZeroMode) (z : OSFourSpace) :
    ‖iteratedFDeriv ℝ n (fun x => readCoefficient (d*r) k u X • modeOnCover k x) z‖ ≤
      (chordK d * (r⁻¹)^12 * 2) * chordMode X k := by
  rw [iteratedFDeriv_const_smul_apply' (modeOnCover_contDiff k n).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (mode_derivative_norm_bound n k z) (abs_nonneg _)).trans
  rw [readCoefficient,abs_mul,abs_of_pos (exp_pos _)]
  have hh := mul_le_mul (chord_poly hd hr hn k) (raw_bound k u (sample X)) (abs_nonneg _)
    (mul_nonneg (mul_nonneg (chordK_nonneg d) (by positivity)) (rawRegularization_nonneg k))
  calc
    _ = √2 * ((latticeFrequency k ^ n * exp (-(d*r)*latticeFrequency k)) *
         |rawCoefficient k u (sample X)|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)
    _ = _ := by
      simp only [chordMode, rawWeight, slot, ← Finset.mul_sum]
      have hsq : (√2)^2 = 2 := sq_sqrt (by norm_num)
      linear_combination (chordK d * (r⁻¹)^12 * rawRegularization k *
        (∑ a : Fin 4, |sample X (k,0,a)|)) * hsq

private def chordComp (d r : ℝ) (X : Sample) :=
  (chordK d * (r⁻¹)^12 * 2) * (4 * chordSize X)

private theorem chord_component {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (u : UnitVector OSFourSpace)
    (X : Sample) {n : ℕ} (hn : n ≤ 6) (z : OSFourSpace) :
    ‖iteratedFDeriv ℝ n (fun x => component (d*r) u X (coverPoint x)) z‖ ≤
      chordComp d r X := by
  simp_rw [component_on_cover (mul_pos hd hr)]
  let M := chordK d * (r⁻¹)^12 * 2
  have hm : 0 ≤ M := mul_nonneg (mul_nonneg (chordK_nonneg d) (by positivity)) zero_le_two
  have hs := (chordMode_sum X).1.mul_left M
  let f := fun k => readCoefficient (d*r) k u X • modeOnCover k
  have hf (k) : ContDiff ℝ ((6:ℕ∞) : WithTop ℕ∞) (f k) :=
    (modeOnCover_contDiff k ((6:ℕ∞) : WithTop ℕ∞)).const_smul (readCoefficient (d*r) k u X)
  have hq (q : ℕ) (k) (x) (hq : (q:ℕ∞) ≤ 6) :
      ‖iteratedFDeriv ℝ q (f k) x‖ ≤ M * chordMode X k :=
    chord_one hd hr u X (by exact_mod_cast hq) k x
  have he := iteratedFDeriv_tsum (v := fun _ k => M * chordMode X k) hf (fun _ _ => hs)
    hq (k := n) (by exact_mod_cast hn)
  change ‖iteratedFDeriv ℝ n (fun y => ∑' k, f k y) z‖ ≤ _
  rw [he]
  have hb := fun k => chord_one hd hr u X hn k z
  have hnorm := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  apply (norm_tsum_le_tsum_norm hnorm).trans
  apply (hnorm.tsum_le_tsum hb hs).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (chordMode_sum X).2 hm

private theorem chord_field {d r : ℝ} (s : ℝ) (hd : 0 < d) (hr : 0 < r)
    (X : Sample) {n : ℕ} (hn : n ≤ 6) (z : OSFourSpace) :
    ‖iteratedFDeriv ℝ n (field s (d*r) X) z‖ ≤
      2 * (|s| * chordComp d r X) := by
  have hK := chordK_nonneg d
  have hx := zero_le_one.trans (chordSize_one X)
  have hM : 0 ≤ |s| * chordComp d r X := by unfold chordComp; positivity
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg zero_le_two hM)
  intro v
  let W := iteratedFDeriv ℝ n (field s (d*r) X) z
  let A := |s| * chordComp d r X * ∏ i, ‖v i‖
  have hb (i : Fin 4) : ‖W v i‖ ≤ A := by
    let L : OSFourSpace →L[ℝ] ℝ := EuclideanSpace.proj i
    change ‖L.compContinuousMultilinearMap W v‖ ≤ A
    unfold W
    rw [← L.iteratedFDeriv_comp_left (field_smooth s (mul_pos hd hr) X).contDiffAt
      (i := n) (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))]
    apply (ContinuousMultilinearMap.le_opNorm _ v).trans
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    change ‖iteratedFDeriv ℝ n (fun x => s • component (d*r) (osAxis i) X (coverPoint x)) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      ((component_smooth (mul_pos hd hr) (osAxis i) X).of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt,
      norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (chord_component hd hr (osAxis i) X hn z) (abs_nonneg s)
  rw [mul_assoc]
  change ‖W v‖ ≤ 2 * A
  have hA : 0 ≤ A := by unfold A; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)).trans
  simp
  nlinarith

/-- Simultaneous uniform operator-norm bounds (including order zero).
All moments are finite and lose at most twelve inverse depth powers per
moment. The readout depth may be rescaled by an arbitrary positive constant. -/
theorem field_six_control (s : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ R : DepthPoint → Sample → ℝ, Measurable (Function.uncurry R) ∧
      (∀ r X, 1 ≤ R r X) ∧
      (∀ r X (n : ℕ), n ≤ 6 → ∀ z, ‖iteratedFDeriv ℝ n (field s (d*r.val) X) z‖ ≤ R r X) ∧
      (∀ p : ℕ, ∃ C : ℝ, ∃ k : ℕ, ∀ r : DepthPoint,
        Integrable (fun X => R r X ^ p) (commonGaussian 4) ∧
        (∫ X, R r X ^ p ∂commonGaussian 4) ≤ C * (r.val⁻¹)^k) := by
  let D := 1+16*|s| *chordK d
  have hK := chordK_nonneg d
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  let R := fun (r : DepthPoint) (X : Sample) => (D * (r.val⁻¹)^12) * chordSize X
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · exact (measurable_const.mul
      (((measurable_subtype_coe.comp measurable_fst).inv).pow_const 12)).mul
      (chordSize_meas.comp measurable_snd)
  · intro r X
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀
        ((one_le_inv₀ r.property.1).mpr r.property.2))) (chordSize_one X)
  · intro r X n hn z
    apply (chord_field s hd r.property.1 X hn z).trans
    calc
      _ = (16 * |s| * chordK d * (r.val⁻¹)^12) * chordSize X := by
        unfold chordComp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
        (zero_le_one.trans (chordSize_one X))
  · intro p
    refine ⟨D^p * (∫ X, chordSize X ^ p ∂commonGaussian 4),12*p,?_⟩
    intro r
    simp only [R, mul_pow]
    refine ⟨(chord_moments p).const_mul _, ?_⟩
    rw [integral_const_mul,pow_mul]
    exact le_of_eq (by ring)

end UV.HeatLinkMaxwell
