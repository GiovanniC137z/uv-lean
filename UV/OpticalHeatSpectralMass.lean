import UV.ExpandedRadialOperatorHeatMultiplier
import UV.OpticalCurrentBox

/-! Scalar spectral measures of the radial heat transfer. Projection onto an
energy retains the overlap with every normalized eigenstate at that energy,
including when the basis inside a degenerate eigenspace is chosen differently. -/
noncomputable section
open MeasureTheory Real Set
open scoped Classical RealInnerProductSpace ENNReal
namespace UV.OpticalCurrentCone
open UV.ExpandedRadialOperator
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (b : HilbertBasis ι ℝ H) (E : ι → ℝ) (s : ℝ)

def radialSpectrum (x : H) : Measure ℝ :=
  Measure.sum fun i => ENNReal.ofReal (⟪b i,x⟫^2) • Measure.dirac (s + E i)

private theorem square_parseval (x : H) :
    HasSum (fun i => ⟪b i,x⟫^2) (‖x‖^2) := by
  simpa only [real_inner_self_eq_norm_sq,real_inner_comm x,pow_two] using b.hasSum_inner_mul_inner x x

theorem radialSpectrum_mass (x : H) :
    radialSpectrum b E s x univ = ENNReal.ofReal (‖x‖^2) := by
  rw [radialSpectrum,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (square_parseval b x).summable,
    (square_parseval b x).tsum_eq]

private theorem exp_contract (he : ∀ i, 0 ≤ E i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    ‖exp (-t*E i)‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (he i))

/-- The time correlator is evaluated against the full, finite positive law,
including the common onsite energy shift. -/
theorem radialSpectrum_laplace [Countable ι] (he : ∀ i, 0 ≤ E i) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    (∫ y, exp (-t*y) ∂radialSpectrum b E s x) =
      exp (-t*s)*⟪x, spectralMultiplier b (fun i => exp (-t*E i)) (exp_contract E he ht) x⟫ := by
  let T := spectralMultiplier b (fun i => exp (-t*E i)) (exp_contract E he ht)
  letI : IsFiniteMeasure (radialSpectrum b E s x) := ⟨by rw [radialSpectrum_mass]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun y : ℝ => exp (-t*y)) (radialSpectrum b E s x) := by
    apply Integrable.of_bound (by fun_prop) (exp (-t*s))
    apply Measure.ae_sum_iff.mpr
    intro i
    apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    change ‖exp (-t*(s+E i))‖ ≤ exp (-t*s)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (he i)) (neg_nonpos.mpr ht))
  rw [radialSpectrum, integral_sum_measure hi]
  simp only [integral_smul_measure, integral_dirac,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rw [← b.tsum_inner_mul_inner x (T x), ←tsum_mul_left]
  apply tsum_congr
  intro i
  have h := spectralMultiplier_repr b (fun i => exp (-t*E i)) (exp_contract E he ht) x i
  simp only [HilbertBasis.repr_apply_apply] at h
  change _ = _*(⟪x,b i⟫*⟪b i,T x⟫)
  rw [show ⟪b i,T x⟫ = _ from h, real_inner_comm x (b i),mul_add,exp_add]
  ring

/-- Any unit Green eigenvector gives a lower bound for the mass, including
when its one-dimensional span is a proper part of a degenerate energy space. -/
theorem radialSpectrum_eigen_atom
    (G : H →L[ℝ] H) (hsym : ∀ x y, ⟪G x,y⟫ = ⟪x,G y⟫)
    (hb : ∀ i, G (b i) = (E i)⁻¹ • b i) (x g : H) {e : ℝ}
    (hg : G g = e⁻¹ • g) (hunit : ‖g‖=1) :
    ENNReal.ofReal (⟪g,x⟫ ^ 2) ≤ radialSpectrum b E s x {s+e} := by
  let a : ι → ℝ := fun i => if E i=e then 1 else 0
  have ha (i) : ‖a i‖ ≤ 1 := by by_cases h : E i=e <;> simp [a,h]
  let y := spectralMultiplier b a ha x
  have hy (i) : ⟪b i,y⟫ = a i*⟪b i,x⟫ := by
    simpa only [HilbertBasis.repr_apply_apply] using spectralMultiplier_repr b a ha x i
  have other (i) (h : E i ≠ e) : ⟪g,b i⟫=0 := by
    have hi := hsym g (b i)
    rw [hg,hb i,real_inner_smul_left,real_inner_smul_right] at hi
    exact (mul_eq_zero.mp (show (e⁻¹-(E i)⁻¹)*⟪g,b i⟫=0 by linarith only [hi])).resolve_left
      (sub_ne_zero.mpr (fun q => h (inv_injective q).symm))
  have eq : ⟪g,x⟫ = ⟪g,y⟫ := by
    rw [← b.tsum_inner_mul_inner g x, ← b.tsum_inner_mul_inner g y]
    apply tsum_congr
    intro i
    rw [hy]
    by_cases h : E i=e
    · simp [a,h]
    · simp [other i h]
  have mass : radialSpectrum b E s x {s+e} = ENNReal.ofReal (‖y‖^2) := by
    rw [radialSpectrum,Measure.sum_apply _ (measurableSet_singleton _),
      ←(square_parseval b y).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (square_parseval b y).summable]
    apply tsum_congr
    intro i
    rw [hy,Measure.smul_apply]
    by_cases h : E i=e
    · simp [a,h]
    · have hn : s+E i ∉ ({s+e} : Set ℝ) := by simpa using h
      simp [a,h,Measure.dirac_apply' _ (measurableSet_singleton _),hn]
  rw [mass,eq]
  apply ENNReal.ofReal_le_ofReal
  have h := abs_real_inner_le_norm g y
  rw [hunit,one_mul] at h
  simpa using sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

end UV.OpticalCurrentCone
