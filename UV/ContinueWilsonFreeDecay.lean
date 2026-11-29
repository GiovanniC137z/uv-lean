import UV.ContinueWilsonFreeSymbol

/-! Exact spinor operator norm and a uniform pointwise inverse-symbol
estimate at g=1. The length Fourier algebra norm is a separate quantity. -/

noncomputable section
open Real Finset
open scoped Matrix Matrix.Norms.L2Operator
open UV.FurtherCurvatureShell (TorusMode)
namespace UV

theorem wilson_free_propagator_norm {a : ℝ} (ha : 0<a) (v : DiracMomentum) :
    ‖freeDiracPropagator a v‖ = (√(‖v‖^2+a^2))⁻¹ := by
  let z := ‖v‖^2+a^2
  have hz : 0<z := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ha)
  have hstar : (freeDiracNumerator a v)ᴴ = freeDiracSymbol a v := by
    simp [freeDiracNumerator,freeDiracSymbol,Matrix.conjTranspose_smul,wilson_slash_hermitian]
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (freeDiracNumerator a v)
  rw [hstar,freeDiracSymbol_mul_numerator,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_of_nonneg hz.le] at hn
  have hnorm : ‖freeDiracNumerator a v‖ = √z :=
    ((Real.sqrt_eq_iff_mul_self_eq hz.le (norm_nonneg _)).mpr hn).symm
  change ‖((z:ℂ)⁻¹) • freeDiracNumerator a v‖ = _
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hz.le,hnorm]
  change z⁻¹ * √z = (√z)⁻¹
  field_simp
  exact Real.sq_sqrt hz.le

theorem wilson_physical_free_bound {m w : ℝ} (hm : 0<m) (hw : 0≤w) (k : TorusMode) (h : Fin 4 → ℝ) :
    ‖((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+wilsonFreeHop w k h)⁻¹‖ ≤
      (m+4*w)/m / wilsonPrincipal m w k := by
  let v := wilsonSineMomentum k h
  let a := wilsonCosineMass m w k h
  let E := (1+∑ i,(k i:ℝ)^2)^2
  have hE : 0<E := by dsimp [E]; positivity
  have hmass : m*E≤a := wilson_cosine_mass_gap m hw k h
  have ha : 0<a := (mul_pos hm hE).trans_le hmass
  rw [wilson_free_exact_inverse hm hw,wilson_free_propagator_norm ha]
  have hval : (m+4*w)/m/wilsonPrincipal m w k = (m*E)⁻¹ := by
    dsimp only [wilsonPrincipal,E]
    field_simp
  rw [hval]
  apply inv_anti₀ (mul_pos hm hE)
  apply hmass.trans
  change a ≤ √(‖v‖^2+a^2)
  exact (Real.le_sqrt ha.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))

theorem wilson_raw_hop_norm {w : ℝ} (hw : 0≤w) (k : TorusMode) (h : Fin 4 → ℝ) (hh : ∀ i,1≤h i) :
    ‖wilsonFreeHop w k h‖ ≤ 4*(1+w) := by
  unfold wilsonFreeHop
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin 4, (1+w) := by
      apply sum_le_sum
      intro j _
      apply (norm_sub_le _ _).trans
      rw [norm_smul,Complex.norm_I,one_mul,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
        norm_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg hw]
      have hg : ‖euclideanGamma j‖=1 := by
        have ht := wilson_slash_opnorm (osAxis j).val
        simpa only [osAxis,diracSlash_single,one_smul,Complex.ofReal_one,EuclideanSpace.norm_single,norm_one] using ht
      rw [hg,mul_one,abs_div,abs_of_nonneg (zero_le_one.trans (hh j))]
      exact add_le_add ((div_le_one (zero_lt_one.trans_le (hh j))).mpr ((abs_sin_le_one _).trans (hh j)))
        (mul_le_of_le_one_right hw (abs_cos_le_one _))
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem wilson_physical_free_remainder {m w : ℝ} (hm : 0<m) (hw : 0≤w) (k : TorusMode)
    (h : Fin 4 → ℝ) (hh : ∀ i,1≤h i) :
    let p := wilsonPrincipal m w k
    let T := wilsonFreeHop w k h
    let S := ((p:ℂ) • (1:DiracMatrix)+T)⁻¹
    ‖S - (p:ℂ)⁻¹ • 1‖ ≤ (4*(1+w)*((m+4*w)/m))/p^2 := by
  intro p T S
  have hp : 0<p := by dsimp [p,wilsonPrincipal]; positivity
  have ha : 0<wilsonCosineMass m w k h :=
    (mul_pos hm (sq_pos_of_pos (by positivity))).trans_le (wilson_cosine_mass_gap m hw k h)
  have hI : ((p:ℂ) • (1:DiracMatrix)+T)*S=1 := by
    change ((_ : ℂ) • _+_)*((_ • _+_)⁻¹)=_
    rw [wilson_free_exact_inverse hm hw,wilson_free_dirac_form,freeDiracSymbol_mul_propagator ha]
  rw [add_mul,smul_mul_assoc,Matrix.one_mul] at hI
  have he : S - (p:ℂ)⁻¹ • 1 = -(p:ℂ)⁻¹ • (T*S) := by
    have hx := congrArg (fun Z : DiracMatrix => (p:ℂ)⁻¹ • Z) hI
    simp only [smul_add,smul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'),one_smul] at hx
    rw [←hx,neg_smul]
    abel
  rw [he,norm_smul,norm_neg,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le]
  calc
    _ ≤ p⁻¹*(4*(1+w)*((m+4*w)/m/p)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      exact (norm_mul_le _ _).trans (mul_le_mul (wilson_raw_hop_norm hw k h hh) (wilson_physical_free_bound hm hw k h)
        (norm_nonneg _) (by positivity))
    _ = _ := by ring

end UV
