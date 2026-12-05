import UV.ContinueFiveBallPortalHeat
import UV.ContinueGaugeRootSpin

/-! Two transverse Fourier probes on the fixed Euclidean sector plane.
The two root charges, five vector components, ghost subtraction, and
quadratic contact enter before the momentum and insertion-time integrals. -/
noncomputable section
namespace UV.RootMagnetic
open MeasureTheory Filter Real Matrix Set UV.SectorPlane
open scoped Topology RealInnerProductSpace

private abbrev PolMatrix := Matrix RootPolarization RootPolarization ℂ

/-- Fourier vertices in a frame adapted to the transverse unit polarization
and momentum. The field strengths of the two waves are opposite imaginary
multiples of their real magnetic matrix. -/
def probeVertex (a p : ℝ) (s : ℂ) : PolMatrix :=
  (a:ℂ) • 1 + s • rootCartanSpin p

private theorem spectral_vertex (a p : ℝ) (s : ℂ) :
    probeVertex a p s * rootCircularBasis =
      rootCircularBasis * diagonal (fun j => (a:ℂ) + s * rootSpinShifts p j) := by
  rw [probeVertex,add_mul,smul_mul,one_mul,smul_mul,rootCartanSpin_eigenframe,
    ← Matrix.mul_smul]
  ext i j
  simp [Matrix.mul_diagonal,smul_eq_mul,mul_add,mul_comm,mul_left_comm]

/-- The trace is taken before simplifying the charged polarization products.
The scalar ghost has no spin vertex and the two root charges have equal
quadratic contributions. -/
def insertionWeight (a p : ℝ) : ℝ :=
  (2 * ((probeVertex a p Complex.I * probeVertex a p (-Complex.I)).trace / 2
    - (a:ℂ)^2)).re

theorem transverse_vertex_trace (a p : ℝ) :
    insertionWeight a p = 3*a^2 + 8*p^2 := by
  let U := rootCircularBasis
  let V := probeVertex a p Complex.I * probeVertex a p (-Complex.I)
  let D := diagonal fun j => ((a:ℂ)+Complex.I*rootSpinShifts p j) *
    ((a:ℂ)+(-Complex.I)*rootSpinShifts p j)
  have eqn : V*U = U*D := by
    dsimp only [V,U,D]
    rw [Matrix.mul_assoc,spectral_vertex,←Matrix.mul_assoc,spectral_vertex,
      Matrix.mul_assoc,Matrix.diagonal_mul_diagonal]
  have hu : U*U.conjTranspose=1 := rootCircularBasis_unitary.2
  have hu' : U.conjTranspose*U=1 := rootCircularBasis_unitary.1
  have traceEq : V.trace = D.trace := by
    calc V.trace = (V*(U*U.conjTranspose)).trace := by rw [hu,mul_one]
         _ = (U*D*U.conjTranspose).trace := by rw [←Matrix.mul_assoc,eqn]
         _ = _ := by rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hu',one_mul]
  change (2*(V.trace/2-(a:ℂ)^2)).re = _
  rw [traceEq]
  simp only [D,Matrix.trace_diagonal,Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_three,
    rootSpinShifts,Sum.elim_inl,Sum.elim_inr,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,pow_two]
  ring

def contactWeight : ℝ :=
  (2 * (((2:ℂ) • (1:PolMatrix)).trace / 2 - 2)).re

theorem transverse_contact_trace : contactWeight = 6 := by
  norm_num [contactWeight, Matrix.trace_smul,Matrix.trace_one,Fintype.card_sum]

def orbital (u : UnitVector ScalarMomentum) (k Q : ScalarMomentum) : ℝ :=
  ⟪u.val,k+Q⟫ + ⟪u.val,k⟫

/-- Fourier action of a single covariant derivative on the ladder k+nQ.
The complex source amplitudes select the two opposite transverse probes. -/
private def covDerivative (k Q : ScalarMomentum) (u : UnitVector ScalarMomentum)
    (A B : ℂ) (j : Fin 4) (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  Complex.I * (((k j + (n:ℝ)*Q j : ℝ):ℂ) * f n +
    (u.val j:ℂ)*(A*f (n-1)+B*f (n+1)))

def kineticFourier (k Q : ScalarMomentum) (u : UnitVector ScalarMomentum)
    (A B : ℂ) (n : ℤ) : ℂ :=
  -∑ j : Fin 4, covDerivative k Q u A B j (covDerivative k Q u A B j
    (fun m => if m=0 then 1 else 0)) n

private theorem real_inner_coords (x y : ScalarMomentum) :
    ⟪x,y⟫ = ∑ j, x j*y j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,mul_comm]

private theorem norm_square_coords (k : ScalarMomentum) :
    (∑ j, k j*k j) = ‖k‖^2 := by
  rw [←real_inner_coords,real_inner_self_eq_norm_sq]

/-- Squaring the minimally coupled derivative produces both routings of the
linear vertex and a contact with coefficient 2 on a unit polarization. -/
theorem transverse_covariant_kinetic (k Q : ScalarMomentum) (u : UnitVector ScalarMomentum)
    (A B : ℂ) :
    kineticFourier k Q u A B 0 = (‖k‖^2:ℝ) + 2*A*B ∧
    kineticFourier k Q u A B 1 = A*(orbital u k Q:ℝ) ∧
    kineticFourier k Q u A B (-1) = B*(orbital u k (-Q):ℝ) := by
  have uu : (∑ j, u.val j*u.val j) = 1 := by rw [norm_square_coords,u.property]; norm_num
  have zero : ∀ j : Fin 4, -(covDerivative k Q u A B j (covDerivative k Q u A B j
      (fun m => if m=0 then 1 else 0)) 0) =
      ((k j*k j:ℝ):ℂ) + (2*A*B)*((u.val j*u.val j:ℝ):ℂ) := by
    intro j
    norm_num [covDerivative]
    ring_nf
    simp [Complex.I_sq]
  have plus : ∀ j : Fin 4, -(covDerivative k Q u A B j (covDerivative k Q u A B j
      (fun m => if m=0 then 1 else 0)) 1) =
      A*((u.val j*(k j+Q j)+u.val j*k j:ℝ):ℂ) := by
    intro j
    norm_num [covDerivative]
    ring_nf
    simp [Complex.I_sq]
  have minus : ∀ j : Fin 4, -(covDerivative k Q u A B j (covDerivative k Q u A B j
      (fun m => if m=0 then 1 else 0)) (-1)) =
      B*((u.val j*(k j-Q j)+u.val j*k j:ℝ):ℂ) := by
    intro j
    norm_num [covDerivative]
    ring_nf
    simp [Complex.I_sq,sub_eq_add_neg]
  unfold kineticFourier orbital
  simp only [←Finset.sum_neg_distrib,zero,plus,minus,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Complex.ofReal_sum,uu,norm_square_coords,Complex.ofReal_one,mul_one]
  simp [real_inner_coords,sub_eq_add_neg]


private def orderedMomentum (t h : ℝ) (Q : ScalarMomentum) (u : UnitVector ScalarMomentum) :=
  ∫ k, insertionWeight (orbital u k Q) ‖Q‖ * portalHeatLeg t h Q k

private theorem ordered_momentum {t : ℝ} (ht : 0<t) (h : ℝ) (Q : ScalarMomentum)
    (u : UnitVector ScalarMomentum) (hu : ⟪u.val,Q⟫=0) :
    orderedMomentum t h Q u = (6/t+8*‖Q‖^2) *
      (π^2/t^2*exp (-(t*‖Q‖^2)*(h*(1-h)))) := by
  let G := portalHeatLeg t h Q
  have ho := portal_gaussian_orbital ht h Q u hu
  have hg := portal_gaussian_spin ht h Q
  have ng : (∫ k, G k) ≠ 0 := by rw [show (∫ k,G k)=_ from hg]; positivity
  have no : (∫ k, (2*⟪u.val,k⟫)^2*G k) ≠ 0 := by rw [show (∫ k, (2*⟪u.val,k⟫)^2*G k)=_ from ho]; exact mul_ne_zero (by positivity) ng
  have eqn (k : ScalarMomentum) :
      insertionWeight (orbital u k Q) ‖Q‖ * G k =
        3 * ((2*⟪u.val,k⟫)^2 * G k) + (8*‖Q‖^2) * G k := by
    rw [transverse_vertex_trace,orbital,inner_add_right,hu]; ring
  unfold orderedMomentum
  change (∫ k, insertionWeight (orbital u k Q) ‖Q‖ * G k) = _
  simp_rw [eqn]
  rw [integral_add ((Integrable.of_integral_ne_zero no).const_mul 3)
    ((Integrable.of_integral_ne_zero ng).const_mul _),integral_const_mul,integral_const_mul]
  dsimp only [G]
  rw [ho,hg]
  ring

/-- The mixed coefficient in ordered Duhamel time differences. For gap h
the first insertion ranges over 0 ≤ a ≤ 1−h. Both Fourier orders and
the single quadratic insertion use the same Fourier volume normalization. -/
def mixedRootHeat (t v : ℝ) (Q : ScalarMomentum) (u : UnitVector ScalarMomentum) : ℝ :=
  exp (-t*v^2)/(2*π)^4 * (t^2 *
    (∫ h in (0:ℝ)..1, ∫ _a in (0:ℝ)..(1-h), orderedMomentum t h Q u + orderedMomentum t h (-Q) u) -
    t*contactWeight * ∫ k : ScalarMomentum, exp (-t*‖k‖^2))

private theorem two_orders (z : ℝ) :
    (∫ h in (0:ℝ)..1, 2*(1-h)*exp (-z*(h*(1-h)))) = portalSpinMark z := by
  let f := fun h : ℝ => exp (-z*(h*(1-h)))
  have cont : Continuous f := by unfold f; fun_prop
  have eqn (h : ℝ) : f (1-h) = f h := by dsimp [f]; congr 1; ring
  have swap := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) (fun h => h * f h) 1
  simp only [sub_self,sub_zero,eqn] at swap
  have c₁ : Continuous (fun h => (1-h)*f h) := (continuous_const.sub continuous_id).mul cont
  have c₂ : Continuous (fun h => h*f h) := continuous_id.mul cont
  change (∫ h in (0:ℝ)..1, 2*(1-h)*f h) = ∫ h in (0:ℝ)..1, f h
  calc _ = 2*(∫ h in (0:ℝ)..1, (1-h)*f h) := by simp_rw [mul_assoc,intervalIntegral.integral_const_mul]
       _ = (∫ h in (0:ℝ)..1, (1-h)*f h)+(∫ h in (0:ℝ)..1, h*f h) := by linarith
       _ = _ := by
         rw [←intervalIntegral.integral_add (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..)]
         apply intervalIntegral.integral_congr
         intro h _
         ring

/-- The mixed response of the two transverse insertions at finite wavelength,
including the normal polarization and the Faddeev–Popov ghosts. -/
theorem mixed_root_heat_formula {t : ℝ} (ht : 0<t) (v : ℝ) (Q : ScalarMomentum)
    (u : UnitVector ScalarMomentum) (hu : ⟪u.val,Q⟫=0) :
    mixedRootHeat t v Q u = exp (-t*v^2)/(4*π*t)^2 *
      (6*t*(portalSpinMark (t*‖Q‖^2)-1)+8*t^2*‖Q‖^2*portalSpinMark (t*‖Q‖^2)) := by
  let X := ‖Q‖^2
  let C := (6/t+8*X)*(π^2/t^2)
  have hv : ⟪u.val,-Q⟫=0 := by simp [hu]
  have hp (h : ℝ) :
      (∫ _a in (0:ℝ)..(1-h), orderedMomentum t h Q u + orderedMomentum t h (-Q) u) =
        C*(2*(1-h)*exp (-(t*X)*(h*(1-h)))) := by
    rw [intervalIntegral.integral_const,ordered_momentum ht h Q u hu,ordered_momentum ht h (-Q) u hv,norm_neg]
    simp only [sub_zero,smul_eq_mul]
    dsimp [C,X]; ring
  rw [mixedRootHeat,transverse_contact_trace,scalar_gaussian_integral ht]
  simp_rw [hp]
  rw [intervalIntegral.integral_const_mul,two_orders]
  dsimp [C,X]
  field_simp
  ring

private theorem response_cancelled {t : ℝ} (ht : 0<t) (v : ℝ)
    (Q : ScalarMomentum) (hq : Q ≠ 0) (u : UnitVector ScalarMomentum) (hu : ⟪u.val,Q⟫=0) :
    mixedRootHeat t v Q u = exp (-t*v^2) *
      (‖Q‖^2/(4*π)^2 * (12*portalMark (t*‖Q‖^2) + 5*portalSpinMark (t*‖Q‖^2))) := by
  have hq' : 0 < ‖Q‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  have h := portal_mark_contact (z:=t*‖Q‖^2) (by positivity)
  field_simp at h
  rw [mixed_root_heat_formula ht v Q u hu]
  field_simp
  linear_combination 3 * h

private theorem free_profile_limit (Q : ScalarMomentum) :
    Tendsto (fun t : ℝ => ‖Q‖^2/(4*π)^2 * (12*portalMark (t*‖Q‖^2) +
      5*portalSpinMark (t*‖Q‖^2))) (𝓝[>] 0) (𝓝 (7*‖Q‖^2/(4*π)^2)) := by
  have hs : Continuous portalSpinMark := by
    unfold portalSpinMark
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp only [Function.uncurry]
    fun_prop
  have hc : Continuous (fun t : ℝ => ‖Q‖^2/(4*π)^2 * (12*portalMark (t*‖Q‖^2) +
      5*portalSpinMark (t*‖Q‖^2))) := by fun_prop (disch := assumption)
  have h0 : portalSpinMark 0=1 := by simp [portalSpinMark]
  convert (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)) using 2
  simp only [zero_mul,portal_mark_zero,h0]; ring

/-- Every probability law of finite normal backgrounds has the same
leading ultraviolet coefficient, including laws without a second moment. -/
theorem averaged_mixed_heat_limit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (Q : ScalarMomentum) (hq : Q≠0) (u : UnitVector ScalarMomentum) (hu : ⟪u.val,Q⟫=0) :
    Tendsto (fun t : ℝ => ∫ v, mixedRootHeat t v Q u ∂ν) (𝓝[>] 0)
      (𝓝 (7*‖Q‖^2/(4*π)^2)) := by
  have he : Tendsto (fun t : ℝ => ∫ v, exp (-t*v^2) ∂ν) (𝓝[>] 0) (𝓝 (∫ _v : ℝ, (1:ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun _ => by fun_prop) _ (integrable_const _) _
    · filter_upwards [self_mem_nhdsWithin] with t ht
      apply Eventually.of_forall
      intro v
      rw [Real.norm_of_nonneg (exp_nonneg _),exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0<t from ht).le) (sq_nonneg _)
    · apply Eventually.of_forall
      intro v
      have ct : Continuous (fun t : ℝ => exp (-t*v^2)) := by fun_prop
      simpa using (ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at he
  have l := he.mul (free_profile_limit Q)
  rw [one_mul] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp_rw [response_cancelled (show 0<t from ht) _ Q hq u hu,integral_mul_const]

/-- The averaged proper-time integral fails local absolute integrability at
zero for every nonzero transverse wave number on this comparison. -/
theorem averaged_mixed_response_diverges (ν : Measure ℝ) [IsProbabilityMeasure ν] {T : ℝ}
    (hT : 0<T) (Q : ScalarMomentum) (hq : Q≠0) (u : UnitVector ScalarMomentum) (hu : ⟪u.val,Q⟫=0) :
    ¬ IntegrableOn (fun t : ℝ => (∫ v, mixedRootHeat t v Q u ∂ν)/t) (Set.Ioo 0 T) := by
  let c := 7*‖Q‖^2/(4*π)^2
  have hp := norm_pos_iff.mpr hq
  have hc : 0<c := by dsimp [c]; positivity
  have h := (averaged_mixed_heat_limit ν Q hq u hu).eventually (lt_mem_nhds (half_lt_self hc))
  obtain ⟨d, hd, hcut⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.and (Ioo_mem_nhdsGT hT))
  intro hi
  have h' := hi.mono_set (s:=Set.Ioo 0 d) (fun t ht => (hcut ht).2)
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioo 0 d) := by
    apply (h'.norm.const_mul (2/c)).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have lb := (hcut ht).1
    have hpos : 0 < ∫ v, mixedRootHeat t v Q u ∂ν := (half_pos hc).trans lb
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le),Real.norm_of_nonneg (div_nonneg hpos.le ht.1.le)]
    rw [←one_div,mul_div_assoc',div_le_div_iff_of_pos_right ht.1]
    calc (1:ℝ) = (2/c)*(c/2) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left lb.le (by positivity)
  have hh : IntegrableOn (fun t : ℝ => t^(-1:ℝ)) (Set.Ioo 0 d) := by simpa only [rpow_neg_one] using hinv
  exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hd).mp hh)


private theorem log_cutoff {T : ℝ} (hT : 0<T) {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun R : ℝ => (∫ t in T*exp (-R)..T, F t/t)/R) atTop (𝓝 (F 0)) := by
  let x (R s : ℝ) := T * exp (-(s*R))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn hF.continuousOn
  have ha : Tendsto (fun R : ℝ => ∫ s in Ioc (0:ℝ) 1, F (x R s)) atTop
      (𝓝 (∫ _s in Ioc (0:ℝ) 1, F 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (.of_forall fun _ => by dsimp [x]; fun_prop) _ (integrable_const _) _
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      apply hB
      refine ⟨by dsimp [x]; positivity,?_⟩
      exact mul_le_of_le_one_right hT.le (exp_le_one_iff.mpr (by nlinarith [mul_nonneg hs.1.le hR.le]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have lim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs.1)).const_mul T
      exact (hF.tendsto 0).comp (by simpa only [x,Function.comp_apply,mul_zero] using lim)
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_const] at ha
  simp only [sub_zero,one_smul] at ha
  apply ha.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),eq_div_iff hR.ne']
  have dx (s : ℝ) : HasDerivAt (x R) (x R s*(-R)) s := by
    dsimp only [x]
    have hd : HasDerivAt (fun a : ℝ => -(a*R)) (-R) s := by
      simpa using ((hasDerivAt_id s).mul_const R).neg
    convert hd.exp.const_mul T using 1
    ring
  have hs := intervalIntegral.integral_comp_mul_deriv' (a:=0) (b:=1) (g:=fun t => F t/t)
    (fun s _ => dx s) (by dsimp [x]; fun_prop)
    (hF.continuousOn.div continuousOn_id (by rintro t ⟨s,_,rfl⟩; dsimp [x]; positivity))
  have hp (s : ℝ) : ((fun t => F t/t) ∘ x R) s * (x R s * -R) = (-R)*F (x R s) := by
    have hx : x R s≠0 := by dsimp [x]; positivity
    dsimp only [Function.comp_apply]
    field_simp
  simp_rw [hp] at hs
  rw [intervalIntegral.integral_const_mul] at hs
  simp only [x,zero_mul,neg_zero,exp_zero,mul_one,one_mul] at hs
  rw [intervalIntegral.integral_symm (T*exp (-R)) T] at hs
  dsimp only [x]
  linarith

/-- At lower cutoff T exp(−R) the coefficient divided by log(T/cutoff)=R
has a limit, even after one common background average without any moment
hypothesis. The action with the minus proper-time sign has the opposite sign. -/
theorem averaged_mixed_log_coefficient (ν : Measure ℝ) [IsProbabilityMeasure ν] {T : ℝ}
    (hT : 0<T) (Q : ScalarMomentum) (hq : Q≠0) (u : UnitVector ScalarMomentum) (hu : ⟪u.val,Q⟫=0) :
    Tendsto (fun R : ℝ => (∫ t in T*exp (-R)..T, (∫ v, mixedRootHeat t v Q u ∂ν)/t)/R)
      atTop (𝓝 (7*‖Q‖^2/(4*π)^2)) := by
  let F (t : ℝ) := (∫ v : ℝ, exp (-(max t 0)*v^2) ∂ν) *
    (‖Q‖^2/(4*π)^2*(12*portalMark (t*‖Q‖^2)+5*portalSpinMark (t*‖Q‖^2)))
  have ce : Continuous (fun t : ℝ => ∫ v : ℝ, exp (-(max t 0)*v^2) ∂ν) := by
    rw [continuous_iff_continuousAt]
    intro t
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun _ => by fun_prop) _ (integrable_const _) _
    · apply Eventually.of_forall
      intro t'
      apply Eventually.of_forall
      intro v
      rw [Real.norm_of_nonneg (exp_nonneg _),exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) (sq_nonneg _)
    · apply Eventually.of_forall
      intro v
      exact (show Continuous (fun t : ℝ => exp (-(max t 0)*v^2)) by fun_prop).tendsto t
  have cs : Continuous portalSpinMark := by
    unfold portalSpinMark
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp only [Function.uncurry]; fun_prop
  have hF : Continuous F := by unfold F; fun_prop (disch := assumption)
  have h := log_cutoff hT hF
  have h₀ : F 0 = 7*‖Q‖^2/(4*π)^2 := by simp [F,portalSpinMark,portal_mark_zero]; ring
  rw [h₀] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have hlt : T*exp (-R) ≤ T := mul_le_of_le_one_right hT.le (exp_le_one_iff.mpr (by linarith))
  have ht' : 0<t := (mul_pos hT (exp_pos _)).trans_le ((uIcc_of_le hlt) ▸ ht).1
  simp_rw [response_cancelled ht' _ Q hq u hu,integral_mul_const]
  simp [F,max_eq_left ht'.le]


end UV.RootMagnetic
