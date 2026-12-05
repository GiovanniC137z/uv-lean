import UV.OpticalCurrentCone
import UV.ContinueOrderedHopMeasure

/-! Absolute continuum weight and spectral atom of the projected optical
pair. The charged spatial trace runs over the whole relative momentum. -/
noncomputable section
namespace UV.OpticalCurrentCone
open Real MeasureTheory Set Matrix UV.SectorPlane
open scoped InnerProductSpace Topology ENNReal

private theorem mark_gaussian {τ : ℝ} (hτ : 0≤τ) (u : UnitVector Three) (q : Three) :
    ‖mark τ u q‖ ≤ 5*exp (-(τ/2)*‖q‖^2) := by
  let x := τ*‖q‖^2/2
  have hx : 0≤x := by dsimp [x]; positivity
  have inn := abs_real_inner_le_norm q u.val
  rw [u.property,mul_one] at inn
  have mag := norm_sub_le u.val ((2*τ*inner ℝ q u.val) • q)
  rw [u.property,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤2*τ by positivity)] at mag
  have pol : ‖u.val-(2*τ*inner ℝ q u.val) • q‖ ≤ 1+4*x := by
    apply mag.trans
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inn (show 0≤2*τ by positivity)) (norm_nonneg q)
    dsimp [x]; nlinarith only [h]
  have cap : x*exp (-x)≤1 := by
    rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]; linarith only [add_one_le_exp x]
  have le1 := exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have p := mul_le_mul_of_nonneg_left pol (exp_pos (-x)).le
  have small : exp (-x)*‖u.val-(2*τ*inner ℝ q u.val) • q‖≤5 := by nlinarith only [p,cap,le1]
  rw [mark,norm_smul,Real.norm_of_nonneg (exp_pos _).le,
    show -(τ*‖q‖^2) = -x + -x by dsimp [x]; ring,exp_add,mul_assoc,
    show -(τ/2)*‖q‖^2 = -x by dsimp [x]; ring,mul_comm (5:ℝ)]
  exact mul_le_mul_of_nonneg_left small (exp_pos _).le

private theorem gaussian_integrable {b : ℝ} (hb : 0<b) : Integrable (fun k : Three => exp (-b*‖k‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=Three) (b:=(b:ℂ)) hb 0 0).norm
  convert h using 1
  funext k
  simp [Complex.norm_exp,Complex.mul_re,←Complex.ofReal_pow]

/-- Integrating the shifted Gaussian in a momentum readout suffices for
absolute summability of the marked spin weight over that same readout. -/
theorem projected_integrable_of_gaussian {X : Type*} [MeasurableSpace X] (η : Measure X) [SFinite η]
    (p : X→Three) (hp : Measurable p) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a τ : ℝ→ℝ} (ha : Measurable a) (hτ : Measurable τ) (apos : ∀ r,0≤a r) (tpos : ∀ r,0<τ r)
    (v : ℝ) (u : UnitVector Three) (P : Three)
    (joint : Integrable (fun w : (ℝ×ℝ)×X => exp (-(τ w.1.1/2)*‖p w.2+w.1.2 • P‖^2)) ((μ.prod chord).prod η)) :
    Integrable (fun k => transitionSquare (projected μ a τ v u P (p k))) η := by
  let M := μ.prod chord
  let G := fun (w : (ℝ×ℝ)×X) => exp (-(τ w.1.1/2)*‖p w.2+w.1.2 • P‖^2)
  let B := |v| * 3 * M.real univ
  let H := fun k : X => ∫ z,G (z,k) ∂M
  have hi : Integrable H η := joint.integral_prod_right
  have base (z : ℝ×ℝ) : |v*exp (-(a z.1*‖P‖))| ≤ |v| := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (apos _) (norm_nonneg _))))
  have bd (k : X) : ‖projected μ a τ v u P (p k)‖≤B := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards with z
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (base z) (mark_bound (tpos _).le _ _) (norm_nonneg _) (abs_nonneg _)
  have dec (k : X) : ‖projected μ a τ v u P (p k)‖ ≤ (|v| * 5)*H k := by
    have int : Integrable (fun z => G (z,k)) M := by
      apply (integrable_const (1:ℝ)).mono' (show Measurable _ by dsimp [G]; fun_prop).aestronglyMeasurable
      filter_upwards with z
      dsimp only [G]
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos (tpos z.1)).le) (sq_nonneg _))
    rw [show (|v| * 5)*H k = ∫ z,(|v| * 5)*G (z,k) ∂M from (integral_const_mul ..).symm]
    apply norm_integral_le_of_norm_le (int.const_mul _)
    filter_upwards with z
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (base z) (mark_gaussian (tpos _).le _ _) (norm_nonneg _) (abs_nonneg _)
  have cont := continuous_projected μ ha hτ apos (fun r => (tpos r).le) v u P
  apply (hi.const_mul (2*B*(|v| * 5))).mono'
  · simp only [transition_square]
    exact ((continuous_const.mul (cont.norm.pow 2)).measurable.comp hp).aestronglyMeasurable
  · filter_upwards with k
    rw [transition_square,Real.norm_of_nonneg (by positivity)]
    have h := mul_le_mul (bd k) (dec k) (norm_nonneg _) ((norm_nonneg _).trans (bd k))
    dsimp only [H] at *
    linarith only [h]

/-- The shifted Gaussian controlling the unprojected current is jointly
integrable over the incoming radial law, Wilson chord and relative momentum. -/
theorem continuum_gaussian_budget (μ : Measure ℝ) [IsFiniteMeasure μ] {τ : ℝ → ℝ}
    (hτ : Measurable τ) (tpos : ∀ r, 0 < τ r)
    (moment : Integrable (fun r => orderedHopGaussianMass (τ r/2)) μ) (P : Three) :
    Integrable (fun w : (ℝ×ℝ)×Three => exp (-(τ w.1.1/2)*‖w.2+w.1.2 • P‖^2))
      ((μ.prod chord).prod volume) := by
  let M := μ.prod chord
  let G := fun (w : (ℝ×ℝ)×Three) => exp (-(τ w.1.1/2)*‖w.2+w.1.2 • P‖^2)
  change Integrable G (M.prod volume)
  apply (integrable_prod_iff (by exact (show Measurable G by dsimp [G]; fun_prop).aestronglyMeasurable)).mpr
  constructor
  · filter_upwards with z
    exact (measurePreserving_add_right volume (z.2 • P)).integrable_comp_of_integrable (gaussian_integrable (show 0<τ z.1/2 from half_pos (tpos _)))
  · apply (moment.comp_fst chord).congr
    filter_upwards with z
    have eq := integral_add_right_eq_self (μ:=volume) (fun k : Three => exp (-(τ z.1/2)*‖k‖^2)) (z.2 • P)
    simpa only [G,Real.norm_of_nonneg (exp_pos _).le] using ((orderedHop_gaussian_mass (half_pos (tpos z.1))).symm.trans eq.symm)

/-- A finite heat-volume moment of the physical radial overlap integrates
the entire spin-summed atom in three spatial dimensions. -/
theorem continuum_atom_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a τ : ℝ→ℝ} (ha : Measurable a) (hτ : Measurable τ) (apos : ∀ r,0≤a r) (tpos : ∀ r,0<τ r)
    (moment : Integrable (fun r => orderedHopGaussianMass (τ r/2)) μ)
    (v : ℝ) (u : UnitVector Three) (P : Three) : Integrable (fun k => transitionSquare (projected μ a τ v u P k)) := by
  exact projected_integrable_of_gaussian volume id measurable_id μ ha hτ apos tpos v u P (continuum_gaussian_budget μ hτ tpos moment P)

/-- The projected band with its onsite energy has a strictly positive
finite atom, hence tests positive on the complement of the forward cone
whenever the external spatial momentum exceeds that energy. -/
theorem projected_spectral_atom (μ : Measure ℝ) [IsFiniteMeasure μ] (mass : μ univ≠0)
    {a τ : ℝ→ℝ} (ha : Measurable a) (hτ : Measurable τ) (apos : ∀ r,0≤a r) (tpos : ∀ r,0<τ r)
    (moment : Integrable (fun r => orderedHopGaussianMass (τ r/2)) μ)
    {v : ℝ} (hv : v≠0) (u : UnitVector Three) (P : Three) (trans : inner ℝ P u.val=0)
    (m initial finalEnergy : ℝ) :
    let E := 2*m+finalEnergy-initial
    let W := fun k => transitionSquare (projected μ a τ v u P k)
    let total := (∫ k,W k)/(2*π)^3
    let ρ := ENNReal.ofReal total • Measure.dirac E
    0<total ∧ 0<ρ {E} ∧ (E<‖P‖ → 0<ρ (Iio ‖P‖)) ∧
      (∀ t : ℝ,(∫ y,exp (-t*y) ∂ρ)=total*exp (-t*E)) := by
  intro E W total ρ
  have hi := continuum_atom_integrable μ ha hτ apos tpos moment v u P
  have zero := (positive_projected_band μ mass ha hτ apos (fun r => (tpos r).le) hv u P trans).1
  have cw := continuous_projected μ ha hτ apos (fun r => (tpos r).le) v u P
  have pos : 0<total := by
    apply div_pos _ (by positivity)
    apply integral_pos_of_integrable_nonneg_nonzero (x:=(0:Three)) _ hi (fun k => by rw [transition_square]; positivity) zero.ne'
    simp only [transition_square]
    fun_prop
  refine ⟨pos,?_,?_,?_⟩
  · simp [ρ,ENNReal.ofReal_pos.mpr pos]
  · intro beyond
    change 0 < (ENNReal.ofReal total • Measure.dirac E) (Iio ‖P‖)
    rw [Measure.smul_apply,Measure.dirac_apply_of_mem (show E∈Iio ‖P‖ from beyond),smul_eq_mul,mul_one]
    exact ENNReal.ofReal_pos.mpr pos
  · intro t
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal pos.le,smul_eq_mul]

end UV.OpticalCurrentCone
