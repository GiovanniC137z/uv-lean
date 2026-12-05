import UV.RestShellPhysicalCurrent

/-! The mass derivative is taken at fixed photon invariant and fixed
complex boundary couplings. On the open mass-shift interval its Hermitian
quadratic form is strictly positive, including destructive spin interference. -/
noncomputable section
namespace UV.PauliCut
open Complex Real Set Filter
open scoped Topology ComplexConjugate

def beta (m E v : ℝ) := Real.sqrt (1-(m^2+v)/E^2)

def cutPolynomial (τ B : ℝ) (f k : ℂ) :=
  ((3/2:ℝ)*Complex.normSq (f+k)*B +
    (1/2:ℝ)*(τ*Complex.normSq k-Complex.normSq f)*B^3)/(12*π^2)

def massForm (τ B : ℝ) (f k : ℂ) :=
  (1-B^2)*Complex.normSq f+2*(conj f*k).re+(1+τ*B^2)*Complex.normSq k

theorem beta_sq {m E v : ℝ} (hE : 0<E) (hv : m^2+v≤E^2) :
    beta m E v ^2=1-(m^2+v)/E^2 :=
  Real.sq_sqrt (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hv))

theorem beta_derivative {m E v : ℝ} (hE : 0<E) (hv : m^2+v<E^2) :
    HasDerivAt (beta m E) (-1/(2*E^2*beta m E v)) v := by
  have pos : 0<1-(m^2+v)/E^2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hv)
  have inside := ((hasDerivAt_id v).const_add (m^2)).div_const (E^2)
  convert (inside.const_sub 1).sqrt pos.ne' using 1
  simp [beta]
  ring

theorem cutPolynomial_derivative {m E v : ℝ} (hE : 0<E) (hv : m^2+v<E^2) (f k : ℂ) :
    let τ := E^2/m^2
    HasDerivAt (fun t => cutPolynomial τ (beta m E t) f k)
      (-(massForm τ (beta m E v) f k)/(16*π^2*E^2*beta m E v)) v := by
  intro τ
  have h := beta_derivative hE hv
  have pos : 0<beta m E v := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr hv))
  have form := ((h.const_mul ((3/2:ℝ)*Complex.normSq (f+k))).add
    ((h.pow 3).const_mul ((1/2:ℝ)*(τ*Complex.normSq k-Complex.normSq f)))).div_const (12*π^2)
  convert form using 1
  simp only [massForm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  field_simp [hE.ne',pos.ne',Real.pi_ne_zero]
  ring

theorem mass_determinant {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : m^2+v≤E^2) :
    (1-beta m E v^2)*(1+(E^2/m^2)*beta m E v^2)-1=beta m E v^2*v/m^2 := by
  rw [beta_sq hE hv]; field_simp; ring

theorem massForm_square (τ B : ℝ) (f k : ℂ) :
    (1-B^2)*massForm τ B f k =
      Complex.normSq (((1-B^2:ℝ):ℂ)*f+k) +
      ((1-B^2)*(1+τ*B^2)-1)*Complex.normSq k := by
  simp only [massForm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem massForm_strict {m E v : ℝ} (hm : 0<m) (hE : 0<E) (hv : 0<v) (cut : m^2+v<E^2)
    {f k : ℂ} (nonzero : f≠0 ∨ k≠0) :
    0<massForm (E^2/m^2) (beta m E v) f k := by
  let B := beta m E v
  have bpos : 0<B := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr cut))
  have A : 0<1-B^2 := by dsimp [B]; rw [beta_sq hE cut.le]; linarith [div_pos (by positivity : 0<m^2+v) (sq_pos_of_pos hE)]
  apply pos_of_mul_pos_right (a:=1-B^2) _ A.le
  rw [massForm_square,mass_determinant hm hE cut.le]
  by_cases hk : k=0
  · subst k
    have hf : f≠0 := nonzero.resolve_right (fun h => h rfl)
    simp only [add_zero,map_zero,mul_zero]
    exact Complex.normSq_pos.mpr (mul_ne_zero (by exact_mod_cast A.ne') hf)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (mul_pos
      (div_pos (mul_pos (sq_pos_of_pos bpos) hv) (sq_pos_of_pos hm)) (Complex.normSq_pos.mpr hk))

end UV.PauliCut
