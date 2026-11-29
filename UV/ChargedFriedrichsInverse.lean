import UV.ChargedFriedrichs
import UV.ChargedHeatPreparation

/-! The Green inverse represents the closed radial form. The test-domain
identity, the closure and the heat laws refer to the very same basis. -/

noncomputable section
open MeasureTheory Set Filter Real UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology ContDiff ENNReal
namespace UV.ChargedBridge

theorem spectral_form_coordinate_unique {J : AngularCharge} (b : ChargedBasis J)
    {v w z : RealRadialL2} (hw : (v,w) ∈ spectralFormGraph b) (hz : (v,z) ∈ spectralFormGraph b) : w=z := by
  apply b.basis.repr.injective
  apply lp.ext
  funext i
  simpa only [b.basis.repr_apply_apply] using (hw i).trans (hz i).symm

/-- Every original smooth test pair is in a linear test domain. Its
ordinary closure in the product Hilbert space is the spectral form graph. -/
theorem friedrichs_test_graph (J : AngularCharge) (b : ChargedBasis J) :
    closure (smoothCorePairs b) = (spectralFormGraph b : Set (RealRadialL2 × RealRadialL2)) := by
  let C : Submodule ℝ (RealRadialL2 × RealRadialL2) := {
    carrier := smoothCorePairs b
    zero_mem' := by
      refine ⟨(spectralFormGraph b).zero_mem,fun _ => 0,contDiff_const,by simp [tsupport,Function.support],?_⟩
      apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℝ 2 radialMeasure,regularRadial_coe (fun _ => (0:ℝ)) continuous_const] with r hr h
      change (0:RealRadialL2) r = _
      rw [h]; exact hr
    add_mem' := by
      rintro x y ⟨hx,u,hu,hsu,hux⟩ ⟨hy,v,hv,hsv,hvy⟩
      refine ⟨(spectralFormGraph b).add_mem hx hy,u+v,hu.add hv,?_,?_⟩
      · apply (closure_minimal (t := tsupport u ∪ tsupport v) ?_ ((isClosed_tsupport u).union (isClosed_tsupport v))).trans (union_subset hsu hsv)
        intro r hr
        by_contra! hn
        have h0 := image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inl h))
        have h1 := image_eq_zero_of_notMem_tsupport (fun h => hn (Or.inr h))
        exact hr (by simp [h0,h1])
      · change x.1+y.1=_
        rw [hux,hvy]
        apply Lp.ext
        filter_upwards [Lp.coeFn_add (regularRadial u hu.continuous) (regularRadial v hv.continuous),
          regularRadial_coe u hu.continuous,regularRadial_coe v hv.continuous,regularRadial_coe (u+v) (hu.add hv).continuous] with r ha h1 h2 h3
        simp only [ha,h3,Pi.add_apply,h1,h2]
    smul_mem' := by
      rintro t x ⟨hx,u,hu,hs,he⟩
      have htu : ContDiff ℝ ∞ (fun r => t*u r) := contDiff_const.mul hu
      refine ⟨(spectralFormGraph b).smul_mem t hx,fun r => t*u r,htu,(tsupport_mul_subset_right (f := fun _ => t) (g := u)).trans hs,?_⟩
      change t • x.1 = _
      rw [he]
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul t (regularRadial u hu.continuous),regularRadial_coe u hu.continuous,
        regularRadial_coe _ htu.continuous] with r h1 h2 h3
      simp only [h1,h3,Pi.smul_apply,smul_eq_mul,h2] }
  have hspan : Submodule.span ℝ (smoothCorePairs b) = C := by
    change Submodule.span ℝ (C : Set (RealRadialL2 × RealRadialL2)) = C
    exact Submodule.span_eq C
  have H := friedrichs_form_closure J b
  rw [hspan] at H
  exact congrArg (fun S : Submodule ℝ (RealRadialL2 × RealRadialL2) => (S : Set (RealRadialL2 × RealRadialL2))) H

/-- The solution to the weak equation with forcing f is precisely
Gf. The universal test ranges over the entire closed form domain. -/
theorem friedrichs_green_weak_iff (J : AngularCharge) (b : ChargedBasis J) (v f : RealRadialL2) :
    (∃ w : RealRadialL2, (v,w) ∈ spectralFormGraph b ∧
      ∀ x z : RealRadialL2, (x,z) ∈ spectralFormGraph b → ⟪w,z⟫_ℝ = ⟪f,x⟫_ℝ) ↔
    v = greenOperator (angularScale_pos J) f := by
  classical
  let G := greenOperator (angularScale_pos J)
  have energy (i : b.index) : 1 ≤ b.energy i := by
    linarith only [(b.classicalMode i).energy_floor,sq_nonneg ((J:ℤ):ℝ)]
  have pos (i : b.index) : 0 < b.energy i := zero_lt_one.trans_le (energy i)
  have Gcoord (i : b.index) : ⟪b.basis i,G f⟫_ℝ = (b.energy i)⁻¹*⟪b.basis i,f⟫_ℝ := by
    have h := greenOperator_symmetric (angularScale_pos J) (b.basis i) f
    change ⟪G (b.basis i),f⟫_ℝ = ⟪b.basis i,G f⟫_ℝ at h
    simpa only [G,b.eigen,real_inner_smul_left] using h.symm
  have eigTest (i : b.index) : (b.basis i, sqrt (b.energy i) • b.basis i) ∈ spectralFormGraph b := by
    intro k
    change ⟪b.basis k,sqrt (b.energy i) • b.basis i⟫_ℝ = _
    rw [real_inner_smul_right]
    by_cases hk : k=i
    · subst k; rfl
    · simp [(orthonormal_iff_ite.mp b.basis.orthonormal) k i,hk]
  constructor
  · rintro ⟨w,hw,H⟩
    apply b.basis.repr.injective
    apply lp.ext
    funext i
    have h := H _ _ (eigTest i)
    rw [real_inner_smul_right,real_inner_comm (b.basis i) w,real_inner_comm (b.basis i) f,hw i,←mul_assoc,
      mul_self_sqrt (pos i).le] at h
    simp only [b.basis.repr_apply_apply]
    change ⟪b.basis i,v⟫_ℝ = ⟪b.basis i,G f⟫_ℝ
    rw [Gcoord,←h,←mul_assoc,inv_mul_cancel₀ (pos i).ne',one_mul]
  · rintro rfl
    let a := fun i => (sqrt (b.energy i))⁻¹ * ⟪b.basis i,f⟫_ℝ
    have hs := (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp (b.basis.repr f).property
    have hm : Memℓp a 2 := by
      apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
      apply Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (norm_nonneg _) _) _ hs
      intro i
      simp only [ENNReal.toReal_ofNat,Real.rpow_two,b.basis.repr_apply_apply]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have hrt : 1 ≤ sqrt (b.energy i) := by simpa using sqrt_le_sqrt (energy i)
      rw [show ‖a i‖ = _ * ‖⟪b.basis i,f⟫_ℝ‖ from norm_mul ..,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
      exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ (zero_lt_one.trans_le hrt)).mpr hrt)
    let W : lp (fun _ : b.index => ℝ) 2 := ⟨a,hm⟩
    let w := b.basis.repr.symm W
    have hw (i : b.index) : ⟪b.basis i,w⟫_ℝ = a i := by
      change ⟪b.basis i,b.basis.repr.symm W⟫_ℝ = _
      rw [←b.basis.repr_apply_apply,b.basis.repr.apply_symm_apply]
    refine ⟨w,fun i => ?_,?_⟩
    · change ⟪b.basis i,w⟫_ℝ = sqrt (b.energy i)*⟪b.basis i,G f⟫_ℝ
      rw [hw,Gcoord]
      dsimp [a]
      have hh := Real.sq_sqrt (pos i).le
      field_simp [(Real.sqrt_pos.mpr (pos i)).ne',(pos i).ne']
      nlinarith only [congrArg (fun t : ℝ => t*⟪b.basis i,f⟫_ℝ) hh]
    · intro x z hpair
      rw [← b.basis.tsum_inner_mul_inner w z,←b.basis.tsum_inner_mul_inner f x]
      apply tsum_congr
      intro i
      rw [real_inner_comm (b.basis i) w,real_inner_comm (b.basis i) f,hw,hpair i]
      dsimp [a]
      field_simp [(Real.sqrt_pos.mpr (pos i)).ne']

end UV.ChargedBridge
