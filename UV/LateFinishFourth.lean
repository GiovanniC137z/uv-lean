import UV.RevisionOSMoments
import Mathlib.MeasureTheory.Function.L2Space

/-! The joint fourth-order bound. All random variables live on the same
probability space. No independence of P and the whitened modes is imposed. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory
open scoped RealInnerProductSpace

variable {ι : Type*} [DecidableEq ι]

def diag (i j : ι) : ℝ := if i=j then 1 else 0

private theorem projection_bound [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : ι → ι → E) (G : ι → ι → ℝ) (P : E)
    (hs : ∀ i j,G i j=G j i)
    (hpair : ∀ i j k l, ⟪Q i j,Q k l⟫ = diag i k * diag j l + diag i l * diag j k)
    (h : ∀ i j, ⟪Q i j,P⟫ = -2*G i j) :
    2*(∑ i,∑ j,G i j^2) ≤ ‖P‖^2 := by
  let R := P+∑ i,∑ j,G i j • Q i j
  have orth (i j) : ⟪Q i j,R⟫ = 0 := by
    simp only [R,inner_add_right,inner_sum,real_inner_smul_right,hpair,h,mul_add,Finset.sum_add_distrib]
    simp [diag,mul_ite]
    linarith [hs i j]
  have sq : 0 ≤ ⟪P,R⟫ := by
    have q : ⟪R,R⟫ = ⟪P,R⟫ := by
      change ⟪P+_,R⟫ = _
      simp only [inner_add_left,sum_inner,real_inner_smul_left,orth,mul_zero,Finset.sum_const_zero,add_zero]
    rw [←q,real_inner_self_eq_norm_sq]
    positivity
  have hp (i j) : ⟪P,Q i j⟫ = -2*G i j := by rw [real_inner_comm,h]
  have e (i j) : G i j * (-2 * G i j) = -2 * G i j^2 := by ring
  simp only [R,inner_add_right,real_inner_self_eq_norm_sq,inner_sum,real_inner_smul_right,hp,e,
    ←Finset.mul_sum] at sq
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The coefficient of t=e² uses only the constant and linear terms of each
unnormalized expectation. Keep the denominator before taking that coefficient. -/
def tiltedMoment (μ : Measure Ω) (P f : Ω → ℝ) (t : ℝ) :=
  ((∫ x,f x ∂μ)+t*(-1/2*(∫ x,f x*P x ∂μ)))/(1+t*(-1/2*(∫ x,P x ∂μ)))

def covarianceCoeff (μ : Measure Ω) (Y : ι → Ω → ℝ) (P : Ω → ℝ) (i j : ι) :=
  deriv (fun t => tiltedMoment μ P (fun x => Y i x*Y j x) t -
    tiltedMoment μ P (Y i) t*tiltedMoment μ P (Y j) t) 0

private theorem tilted_deriv (μ : Measure Ω) (P f : Ω → ℝ) :
    HasDerivAt (tiltedMoment μ P f)
      (-1/2*(∫ x,f x*P x ∂μ) - (∫ x,f x ∂μ)*(-1/2*(∫ x,P x ∂μ))) 0 := by
  have d (A B : ℝ) : HasDerivAt (fun t => A+t*B) B 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A
  simpa only [zero_mul,add_zero,mul_one,one_pow,div_one] using
    (d (∫ x,f x ∂μ) (-1/2*(∫ x,f x*P x ∂μ))).div (d 1 (-1/2*(∫ x,P x ∂μ))) (by simp)

private theorem inner_integral {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫ = ∫ x, f x*g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]
  simp [RCLike.inner_apply,mul_comm]

/-- Using the centered Gaussian moment rule for the whitened coordinates
gives the normalized covariance coefficient and the sharp Hilbert-Schmidt
bound. The fourth-order potential is arbitrary, since it cannot contribute
to the first variation in t. -/
theorem joint_fourth [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → ℝ} (hW : OSWickMoments μ Y diag)
    {P : Ω → ℝ} (hP : MemLp P 2 μ) :
    let G := covarianceCoeff μ Y P
    (∀ i j, G i j = -1/2 * ∫ x, (Y i x*Y j x - diag i j)*P x ∂μ) ∧
    2*(∑ i,∑ j,G i j^2) ≤ ∫ x,(P x-(∫ y,P y ∂μ))^2 ∂μ := by
  intro G
  let Z := fun i j x => Y i x*Y j x
  let Q := fun i j x => Z i j x - diag i j
  let B := fun x => P x-(∫ y,P y ∂μ)
  have b : MemLp B 2 μ := hP.sub (memLp_const _)
  have m (i) : (∫ x,Y i x ∂μ) = 0 := by
    simpa [osMonomial,osWickMoment] using hW.moment 1 [i] (by simp)
  have m₂ (i j) : (∫ x,Z i j x ∂μ) = diag i j := by
    simpa [Z,osMonomial,osWickMoment] using hW.moment 1 [i,j] (by simp)
  have m₄ (i j k l) : (∫ x,Z i j x*Z k l x ∂μ) =
      diag i j * diag k l + diag i k * diag j l + diag i l * diag j k := by
    simpa [Z,osMonomial,osWickMoment,List.zipIdx,List.eraseIdx,mul_assoc,add_assoc] using
      hW.moment 2 [i,j,k,l] (by simp)
  have iz (i j) : MemLp (Z i j) 2 μ := by
    have hz : Integrable (Z i j) μ := by simpa [Z,osMonomial] using (show Integrable (fun x => osMonomial Y [i,j] x) μ from hW.integrable _)
    apply (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mpr
    simpa [Z,sq,osMonomial,mul_assoc] using (show Integrable (fun x => osMonomial Y [i,j,i,j] x) μ from hW.integrable _)
  have iq (i j) : MemLp (Q i j) 2 μ := (iz i j).sub (memLp_const _)
  have prod {f g : Ω → ℝ} (u : MemLp f 2 μ) (v : MemLp g 2 μ) :
      Integrable (fun x => f x*g x) μ := u.integrable_mul v
  have eqn (i j) : G i j = -1/2 * ∫ x,Q i j x * P x ∂μ := by
    have h := ((tilted_deriv μ P (Z i j)).sub ((tilted_deriv μ P (Y i)).mul
      (tilted_deriv μ P (Y j)))).deriv
    refine h.trans ?_
    simp only [tiltedMoment,zero_mul,add_zero,div_one,m,m₂,Q,sub_mul]
    rw [integral_sub (prod (iz i j) hP) ((hP.integrable (by norm_num)).const_mul _),
      integral_const_mul]
    ring
  refine ⟨eqn,?_⟩
  have hm (i j) : (∫ x,Q i j x ∂μ)=0 := by
    simp only [Q,integral_sub ((iz i j).integrable (by norm_num)) (integrable_const _),m₂]
    simp
  have cov (i j k l) : (∫ x,Q i j x*Z k l x ∂μ) =
      diag i k * diag j l + diag i l * diag j k := by
    simp only [Q,sub_mul]
    rw [integral_sub (prod (iz i j) (iz k l))
      (((iz k l).integrable (by norm_num)).const_mul _),integral_const_mul,m₂,m₄]
    ring
  have red (i j) (f : Ω → ℝ) (h : MemLp f 2 μ) (c : ℝ) :
      (∫ x,Q i j x * (f x-c) ∂μ) = ∫ x,Q i j x*f x ∂μ := by
    simp only [mul_sub]
    rw [integral_sub (prod (iq i j) h) (((iq i j).integrable (by norm_num)).mul_const _),
      integral_mul_const,hm,zero_mul,sub_zero]
  rw [show (∫ x,(P x-(∫ y,P y ∂μ))^2 ∂μ) = ‖b.toLp B‖^2 by
    rw [←real_inner_self_eq_norm_sq,inner_integral]; simp only [B,sq]]
  refine projection_bound (fun i j => (iq i j).toLp (Q i j)) G (b.toLp B) ?_ ?_ ?_
  · intro i j
    have e : Q i j = Q j i := by funext x; simp [Q,Z,diag,mul_comm,eq_comm]
    rw [eqn,eqn,e]
  · intro i j k l
    rw [inner_integral]
    exact (red i j _ (iz k l) (diag k l)).trans (cov i j k l)
  · intro i j
    rw [inner_integral,eqn]
    exact (red i j _ hP _).trans (by ring)

end UV.LateFinish
