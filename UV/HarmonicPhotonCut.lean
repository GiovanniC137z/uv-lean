import UV.HarmonicExitCut
import UV.HelicityAngularIntegral
import UV.PauliCutDeficit

/-! Both one-loop channels at the harmonic threshold. The positive
mass m and per-particle shell magnitude E = ω⋆ = √S/2 refer to a fixed sector plane. -/
noncomputable section
namespace UV.HarmonicExit
open Real MeasureTheory Set PauliCut HelicityCut
open scoped Interval

def dirac (m E v : ℝ) := cutPolynomial (E^2/m^2) (beta m E v) 1 0
def photon (m E v : ℝ) := shape ((m^2+v)/E^2)
def photonLoss (m E v : ℝ) :=
  let b := beta m E v
  (1/b+2*b-2*b^2*rapidity b)/E^2

/-- Common conditions used exactly once for integration by parts. -/
structure CutOn (U : ℝ) (C g : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn C (Icc 0 U)
  closes : C U=0
  differential : ∀ v∈Ioo 0 U, HasDerivAt (fun x => -C x) (g v) v
  integrable : IntervalIntegrable g volume 0 U
  positive : ∀ v∈Ioo 0 U, 0<C v

theorem dirac_on {m E : ℝ} (hm : 0<m) (he : m<E) :
    CutOn (E^2-m^2) (dirac m E) (massLoss m E 1 0) := by
  have ep := hm.trans he
  refine ⟨by unfold dirac cutPolynomial beta; fun_prop,?_,?_,?_,?_⟩
  · simp [dirac,cutPolynomial,beta,show m^2+(E^2-m^2)=E^2 by ring,ep.ne']
  · intro v hv
    simpa only [dirac,massLoss,neg_div,neg_neg] using
      (cutPolynomial_derivative (m:=m) (v:=v) ep (by linarith [hv.2]) 1 0).neg
  · exact (paired_cut_deficit hm he zero_lt_one (Or.inl one_ne_zero : (1:ℂ)≠0 ∨ (0:ℂ)≠0)).1
  · intro v hv
    have inside : m^2+v<E^2 := by linarith [hv.2]
    have bp : 0<beta m E v := sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr inside))
    have b2 := beta_sq ep inside.le
    have strict : beta m E v^2<1 := by rw [b2]; have := hv.1; exact sub_lt_self _ (by positivity)
    unfold dirac cutPolynomial; simp only [add_zero,map_one,map_zero,mul_zero,zero_sub]
    apply div_pos _ (by positivity)
    nlinarith [mul_lt_mul_of_pos_right strict bp]

theorem photon_on {m E : ℝ} (hm : 0<m) (he : m<E) :
    CutOn (E^2-m^2) (photon m E) (photonLoss m E) := by
  let U := E^2-m^2
  let b := beta m E
  have ep := hm.trans he
  have u : 0<U := sub_pos.mpr ((sq_lt_sq₀ hm.le ep.le).mpr he)
  have bc : Continuous b := by unfold b beta; fun_prop
  have norm (v : ℝ) (hv : v∈Icc 0 U) : b v<1 := by
    have h : m^2+v≤E^2 := by linarith [show v≤E^2-m^2 from hv.2]
    have eq := beta_sq ep h
    have nv : 0<m^2+v := by linarith [sq_pos_of_pos hm,hv.1]
    have := div_pos nv (sq_pos_of_pos ep)
    change beta m E v<1; nlinarith
  have rc : ContinuousOn (fun v => rapidity (b v)) (Icc 0 U) :=
    (((continuous_const.add bc).continuousOn.log (fun v _ => by have := sqrt_nonneg (1-(m^2+v)/E^2); change 1+beta m E v≠0; unfold beta; positivity)).sub
      ((continuous_const.sub bc).continuousOn.log (fun v h => (sub_pos.mpr (norm v h)).ne'))).div_const 2
  have dc (v : ℝ) (h : v∈Ioo 0 U) : 0<(m^2+v)/E^2 ∧ (m^2+v)/E^2<1 :=
    ⟨div_pos (add_pos (sq_pos_of_pos hm) h.1) (sq_pos_of_pos ep),
      (div_lt_one (sq_pos_of_pos ep)).mpr (by linarith [show v<E^2-m^2 from h.2])⟩
  have deriv (v : ℝ) (hv : v∈Ioo 0 U) : HasDerivAt (fun x => -photon m E x) (photonLoss m E v) v := by
    obtain ⟨p,l⟩ := dc v hv
    have d := ((shape_derivative p l).comp v (((hasDerivAt_id v).const_add (m^2)).div_const (E^2))).neg
    convert d using 1
    dsimp [photonLoss,beta]; ring
  change CutOn U _ _
  refine ⟨?_,?_,deriv,?_,fun v h => positive_shape (dc v h).1 (dc v h).2⟩
  · exact (bc.continuousOn.mul (continuousOn_const.add (bc.pow 2).continuousOn)).add
      ((continuousOn_const.sub (bc.pow 4).continuousOn).mul rc)
  · simp [U,photon,shape,spinFactor,rapidity,show m^2+(E^2-m^2)=E^2 by ring,ep.ne']
  · let sing := fun v => 1/(2*E^2*b v)
    have ig : IntervalIntegrable sing volume 0 U := by
      apply intervalIntegral.intervalIntegrable_deriv_of_nonneg bc.neg.continuousOn
      · rw [min_eq_left u.le,max_eq_right u.le]
        intro x h
        simpa only [sing,b,neg_div,neg_neg] using (beta_derivative (m:=m) (v:=x) ep
          (by linarith [show x<E^2-m^2 from h.2])).neg
      · intro x _; unfold sing b beta; positivity
    have reg : ContinuousOn (fun v => (2*b v-2*b v^2*rapidity (b v))/E^2) (uIcc 0 U) := by
      rw [uIcc_of_le u.le]
      exact (((continuous_const.mul bc).continuousOn).sub (((continuous_const.mul (bc.pow 2)).continuousOn).mul rc)).div_const _
    have id : photonLoss m E = fun v => 2*sing v+(2*b v-2*b v^2*rapidity (b v))/E^2 := by
      funext v; dsimp [photonLoss,sing,b]; ring
    rw [id]
    exact (ig.const_mul 2).add reg.intervalIntegrable

theorem channel_cut {m E a : ℝ} (hm : 0<m) (he : m<E) (ha : 0<a)
    {C loss : ℝ → ℝ} (h : CutOn (E^2-m^2) C loss) :
    let U := E^2-m^2
    closedCut a U loss=C 0-(if a<U then ∫ v in a..U,exitDensity a v*C v else 0) ∧
    (U≤a → closedCut a U loss=C 0) ∧ (a<U → closedCut a U loss<C 0) := by
  intro U
  have u : 0<U := sub_pos.mpr ((sq_lt_sq₀ hm.le (hm.trans he).le).mpr he)
  have eq := cut_identity ha u h.continuousOn h.closes h.differential h.integrable
  refine ⟨eq,fun hu => by simpa [not_lt.mpr hu] using eq,?_⟩
  intro hu
  rw [eq,if_pos hu]
  exact sub_lt_self _ (strict_heavy_loss ha hu (h.continuousOn.mono (Icc_subset_Icc ha.le le_rfl))
    (fun v hv => h.positive v ⟨ha.trans hv.1,hv.2⟩))

end UV.HarmonicExit
