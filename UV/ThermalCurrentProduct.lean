import UV.ThermalPairCAR

/-! Keep the damping inside the squared current. Passing over arbitrary
finite mode sets covers both discrete boxes and their infinite mode domains. -/
noncomputable section
open Real Filter
open scoped Topology ComplexInnerProductSpace
namespace UV.ThermalPair

theorem magnetic_product {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℝ} (hr : 0≤r) (g : ℝ) (k : ι → ℝ) (hk : ∀ j, 0≤k j) (a J : ι → H)
    (ha : Summable (fun j => k j*‖a j‖^2)) (hJ : Summable (fun j => ‖J j‖^2)) :
    let W := fun j => sqrt 2*g*exp (-r*k j)*sqrt (k j)*(⟪a j,J j⟫).re
    let S := fun j => exp (-2*r*k j)*‖J j‖^2
    Summable S ∧ (∑' j,S j) ≤ ∑' j,‖J j‖^2 ∧
      |∑' j,W j| ≤ sqrt 2*|g| *sqrt (∑' j,k j*‖a j‖^2)*sqrt (∑' j,S j) := by
  intro W S
  have hb (i) : S i≤‖J i‖^2 :=
    mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.mpr (by
      rw [show -2*r*k i=-(2*r*k i) by ring]
      exact neg_nonpos.mpr (mul_nonneg (by positivity) (hk i))))
  have hs : Summable S := hJ.of_nonneg_of_le (fun _ => by unfold S; positivity) hb
  refine ⟨hs,hs.tsum_le_tsum hb hJ,?_⟩
  have hw : Summable W := summable_abs_iff.mp (magnetic_form_bound hr g k hk a J ha hJ).1
  let x := fun i => sqrt (k i)*‖a i‖
  let y := fun i => exp (-r*k i)*‖J i‖
  have hx (i) : x i^2=k i*‖a i‖^2 := by simp [x,mul_pow,sq_sqrt (hk i)]
  have hy (i) : y i^2=S i := by
    unfold y S
    rw [mul_pow,sq (exp _),←exp_add,show -r*k i+ -r*k i= -2*r*k i by ring]
  have h (s : Finset ι) : |∑ i ∈ s,W i| ≤
      sqrt 2*|g| *sqrt (∑ i∈s,k i*‖a i‖^2)*sqrt (∑ i∈s,S i) := by
    have ht := Real.sum_mul_le_sqrt_mul_sqrt s x y
    simp only [hx,hy] at ht
    rw [mul_assoc (sqrt _ * _)]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans _ (mul_le_mul_of_nonneg_left ht
      (by positivity : 0≤sqrt 2*|g|)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hI := (Complex.abs_re_le_norm (⟪a i,J i⟫)).trans (norm_inner_le_norm _ _)
    simp only [W,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hI (by positivity : 0≤sqrt 2*|g| *exp (-r*k i)*sqrt (k i))).trans_eq
      (by unfold x y;ring)
  exact le_of_tendsto_of_tendsto' hw.hasSum.abs
    ((ha.hasSum.sqrt.const_mul _).mul hs.hasSum.sqrt) h

end UV.ThermalPair
