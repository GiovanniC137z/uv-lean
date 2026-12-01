import UV.RelativeChordConstantVolume

/-! The first two derivatives of the external-field log density, with one
integrable momentum bound on every bounded interval of field amplitudes. -/
noncomputable section
namespace UV.RelativeSoft
open Real Set UV.SectorPlane UV.HeatMaxwell
open scoped SchwartzMap RealInnerProductSpace
open private soft_log_difference from UV.RelativeChordConstantProduct

private abbrev P := EuclideanPlaneMomentum

private def chordSchwartz {σ : ℝ} (hs : 0<σ) : 𝓢(P,P) :=
  let width := (LinearEquiv.smulOfUnit (M:=P) (Units.mk0 σ hs.ne')).toContinuousLinearEquiv
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.id ℝ P).hasTemperateGrowth
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ width UV.GaussianSymbol.gaussian)

private theorem chord_apply {σ : ℝ} (hs : 0<σ) (p : P) : chordSchwartz hs p=softChord σ p := by
  change exp (-‖σ • p‖^2) • p=_
  rw [norm_smul,Real.norm_of_nonneg hs.le,mul_pow]; rfl

private theorem gradient_bound {m : ℝ} (hm : 0<m) (p : P) : ‖softLogGradient m p‖≤2/m := by
  rw [softLogGradient,norm_smul,Real.norm_of_nonneg (by positivity : 0≤4/(m^2+‖p‖^2)),
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hm]
  nlinarith only [sq_nonneg (m-‖p‖)]

private theorem hessian_bound {m : ℝ} (hm : 0<m) (p : P) : ‖softLogHessian m p‖≤12/m^2 := by
  let D := m^2+‖p‖^2
  have hD : 0<D := by dsimp [D]; positivity
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,ContinuousLinearMap.norm_id,Real.norm_of_nonneg (by positivity : 0≤4/D),
    Real.norm_of_nonneg (by positivity : 0≤8/D^2),mul_one,softOuter,ContinuousLinearMap.norm_smulRight_apply,innerSL_apply_norm,←sq]
  have hsq : ‖p‖^2≤D := le_add_of_nonneg_left (sq_nonneg m)
  calc
    _ ≤ 4/D+8/D^2*D := add_le_add_left (mul_le_mul_of_nonneg_left hsq (by positivity)) _
    _ = 12/D := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hm) (le_add_of_nonneg_right (sq_nonneg _))

private def ray (v p : P) (t : ℝ) := p+t • v

private def shifted (H : 𝓢(P,P)) (v p : P) (t : ℝ) := p+H (ray v p t)-H p

private def slope (H : 𝓢(P,P)) (v : P) := SchwartzMap.pderivCLM ℝ v H

private def first (m : ℝ) (H : 𝓢(P,P)) (v p : P) (t : ℝ) :=
  inner ℝ (softLogGradient m (shifted H v p t)) (slope H v (ray v p t))

private def second (m : ℝ) (H : 𝓢(P,P)) (v p : P) (t : ℝ) :=
  let z := ray v p t
  let w := shifted H v p t
  let a := slope H v z
  inner ℝ (softLogGradient m w) (slope (slope H v) v z) + inner ℝ (softLogHessian m w a) a

private theorem diff_ray (H : 𝓢(P,P)) (v p : P) (t : ℝ) :
    HasDerivAt (fun s => H (ray v p s)) (slope H v (ray v p t)) t := by
  have h : HasDerivAt (ray v p) v t := by simpa only [ray,one_smul] using ((hasDerivAt_id t).smul_const v).const_add p
  exact (H.hasFDerivAt _).comp_hasDerivAt t h

private theorem diff_shift (H : 𝓢(P,P)) (v p : P) (t : ℝ) :
    HasDerivAt (shifted H v p) (slope H v (ray v p t)) t :=
  ((diff_ray H v p t).const_add p).sub_const _

private theorem field_eq {σ : ℝ} (hs : 0<σ) (e m : ℝ) (u : ConeUnitDirection) (p : P) :
    constantFieldDensity e m σ p u = fun t => softLog m (shifted (chordSchwartz hs) (e • u.val) p t)-softLog m p := by
  funext t; simp only [constantFieldDensity,shifted,ray,chord_apply,smul_smul,mul_comm t e]

private theorem diff_first {σ m : ℝ} (hs : 0<σ) (hm : 0<m) (e : ℝ) (u : ConeUnitDirection) (p : P) (t : ℝ) :
    HasDerivAt (constantFieldDensity e m σ p u) (first m (chordSchwartz hs) (e • u.val) p t) t := by
  rw [field_eq hs]; exact ((soft_log_hasFDerivAt m _ (by positivity)).comp_hasDerivAt t (diff_shift ..)).sub_const _

private theorem diff_second {m : ℝ} (hm : 0<m) (H : 𝓢(P,P)) (v p : P) (t : ℝ) :
    HasDerivAt (first m H v p) (second m H v p t) t :=
  ((soft_log_gradient_hasFDerivAt m _ (by positivity)).comp_hasDerivAt t (diff_shift H v p t)).inner ℝ
    (diff_ray (slope H v) v p t)

private def packet (p : P) := ((1+‖p‖)^6)⁻¹

private theorem shift_bound (G : 𝓢(P,P)) (v : P) (R : ℝ) (hR : 0≤R) :
    ∃ B : ℝ, 0≤B ∧ ∀ t p, |t|≤R → ‖G (ray v p t)‖≤B*packet p := by
  let K : ℝ := 2^6*(Finset.Iic (6,0)).sup (fun j : ℕ×ℕ => SchwartzMap.seminorm ℝ j.1 j.2) G
  have win x : (1+‖x‖)^6*‖G x‖≤K := by
    simpa only [K,norm_iteratedFDeriv_zero] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜:=ℝ) (m:=(6,0)) (le_refl 6) (le_refl 0) G x
  have hK := (by positivity : 0≤(1+‖(0:P)‖)^6*‖G 0‖).trans (win 0)
  let M := 1+R*‖v‖
  have hM : 0≤M := by dsimp [M]; positivity
  refine ⟨M^6*K,by positivity,?_⟩
  intro t p ht
  let z := ray v p t
  have tri : ‖p‖≤‖z‖+‖t • v‖ := by simpa only [z,ray,add_sub_cancel_right] using norm_sub_le (ray v p t) (t • v)
  rw [norm_smul,Real.norm_eq_abs] at tri
  have ratio : 1+‖p‖≤M*(1+‖z‖) := by
    dsimp only [M]; nlinarith only [tri,mul_le_mul_of_nonneg_right ht (norm_nonneg v),mul_nonneg (mul_nonneg hR (norm_nonneg v)) (norm_nonneg z)]
  rw [packet,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  have power := pow_le_pow_left₀ (by positivity) ratio 6
  rw [mul_pow] at power
  exact (mul_le_mul_of_nonneg_right power (norm_nonneg (G z))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (win z) (by positivity))

/-- On a bounded interval of amplitudes the density and both of its
actual derivatives share a sixth-power momentum majorant. -/
theorem relative_chord_field_derivative_bounds {σ m : ℝ} (hs : 0<σ) (hm : 0<m) (e : ℝ)
    (u : ConeUnitDirection) {R : ℝ} (hR : 0≤R) :
    ∃ C : ℝ, 0≤C ∧ ∀ t p, |t|≤R →
      let F := constantFieldDensity e m σ p u
      ‖F t‖≤C*((1+‖p‖)^6)⁻¹ ∧ ‖deriv F t‖≤C*((1+‖p‖)^6)⁻¹ ∧
      ‖deriv (deriv F) t‖≤C*((1+‖p‖)^6)⁻¹ := by
  let H := chordSchwartz hs
  let v := e • u.val
  obtain ⟨B,hB,h₀⟩ := shift_bound H v R hR
  obtain ⟨J,hJ,h₁⟩ := shift_bound (slope H v) v R hR
  obtain ⟨K,hK,h₂⟩ := shift_bound (slope (slope H v) v) v R hR
  let G := 2/m
  let A := 12/m^2
  have hg : 0≤G := by dsimp [G]; positivity
  have ha : 0≤A := by dsimp [A]; positivity
  refine ⟨G*(B+B)+G*J+(A*J*J+G*K),by positivity,?_⟩
  intro t p ht F
  let z := ray v p t
  let w := shifted H v p t
  let a := slope H v z
  let b := slope (slope H v) v z
  have pk : 0≤packet p := by unfold packet; positivity
  have pk1 : packet p≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg p]))
  have j : ‖a‖≤J*packet p := h₁ t p ht
  have j1 : ‖a‖≤J := j.trans (mul_le_of_le_one_right hJ pk1)
  have k : ‖b‖≤K*packet p := h₂ t p ht
  have hbase : ‖H p‖≤B*packet p := by simpa only [ray,zero_smul,add_zero] using h₀ 0 p (by simpa using hR)
  have g := gradient_bound hm w
  have d0 : ‖F t‖≤G*(B+B)*packet p := by
    rw [show F t=softLog m w-softLog m p from congrFun (field_eq hs e m u p) t]
    apply (soft_log_difference hm w p).trans
    rw [show w-p=H z-H p by dsimp only [w,shifted,z]; abel]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (h₀ t p ht) hbase)) hg).trans_eq (by ring)
  have fd : deriv F=first m H v p := funext fun t => (diff_first hs hm e u p t).deriv
  have d1 : ‖deriv F t‖≤G*J*packet p := by
    rw [fd]; exact (norm_inner_le_norm ..).trans ((mul_le_mul g j (norm_nonneg _) hg).trans_eq (by ring))
  have d2 : ‖deriv (deriv F) t‖≤(A*J*J+G*K)*packet p := by
    rw [fd,(diff_second hm H v p t).deriv]
    apply (norm_add_le ..).trans
    have Hq := ((softLogHessian m w).le_opNorm a).trans (mul_le_mul (hessian_bound hm w) j1 (norm_nonneg _) ha)
    exact (add_le_add ((norm_inner_le_norm ..).trans (mul_le_mul g k (norm_nonneg _) hg))
      ((norm_inner_le_norm ..).trans (mul_le_mul Hq j (norm_nonneg _) (mul_nonneg ha hJ)))).trans_eq (by ring)
  change _≤_*packet p ∧ _≤_*packet p ∧ _≤_*packet p
  have b0 := mul_nonneg (mul_nonneg hg (add_nonneg hB hB)) pk
  have b1 := mul_nonneg (mul_nonneg hg hJ) pk
  have b2 := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg ha hJ) hJ) (mul_nonneg hg hK)) pk
  exact ⟨by linarith only [d0,b1,b2],by linarith only [d1,b0,b2],by linarith only [d2,b0,b1]⟩

/-- The field derivatives used below are genuine derivatives at every real
amplitude for positive mass and width. All three integrands are continuous in momentum. -/
theorem relative_chord_field_derivatives {σ m : ℝ} (hs : 0<σ) (hm : 0<m) (e t : ℝ) (u : ConeUnitDirection) :
    let F := fun p => constantFieldDensity e m σ p u
    (∀ p, HasDerivAt (F p) (deriv (F p) t) t ∧ HasDerivAt (deriv (F p)) (deriv (deriv (F p)) t) t) ∧
    Continuous (fun p => F p t) ∧ Continuous (fun p => deriv (F p) t) ∧ Continuous (fun p => deriv (deriv (F p)) t) := by
  intro F
  let H := chordSchwartz hs
  let v := e • u.val
  have fd p : deriv (F p)=first m H v p := funext (fun s => (diff_first hs hm e u p s).deriv)
  have hlog : Continuous (softLog m) := continuous_iff_continuousAt.mpr fun p =>
    (soft_log_hasFDerivAt m p (by positivity)).continuousAt
  have grad : Continuous (softLogGradient m) := continuous_iff_continuousAt.mpr fun p =>
    (soft_log_gradient_hasFDerivAt m p (by positivity)).continuousAt
  have rayC : Continuous (fun p => ray v p t) := continuous_id.add continuous_const
  have shiftC : Continuous (fun p => shifted H v p t) := (continuous_id.add (H.continuous.comp rayC)).sub H.continuous
  have aC := (slope H v).continuous.comp rayC
  have bC := (slope (slope H v) v).continuous.comp rayC
  refine ⟨fun p => ⟨(diff_first hs hm e u p t).differentiableAt.hasDerivAt,by rw [fd]; exact (diff_second hm H v p t).differentiableAt.hasDerivAt⟩,?_,?_,?_⟩
  · simp only [F,field_eq hs]; exact (hlog.comp shiftC).sub hlog
  · simp only [fd,first]; exact (grad.comp shiftC).inner aC
  · simp only [fd,(diff_second hm H v _ t).deriv,second]
    apply ((grad.comp shiftC).inner bC).add
    apply Continuous.inner _ aC
    simp only [softLogHessian,softOuter,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply]
    have denom : Continuous (fun p => m^2+‖shifted H v p t‖^2) := continuous_const.add (shiftC.norm.pow 2)
    have pos p : 0<m^2+‖shifted H v p t‖^2 := by positivity
    exact ((continuous_const.div denom (fun p => (pos p).ne')).smul aC).sub
      ((continuous_const.div (denom.pow 2) (fun p => (pow_pos (pos p) 2).ne')).smul ((shiftC.inner aC).smul shiftC))

end UV.RelativeSoft
