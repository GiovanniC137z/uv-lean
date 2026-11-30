import UV.ThermalPairContinuum
import UV.ContinueOrderedTorusGaussian
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The equal-position bound on the CAR pair current in the thermal comparison.
The heat width and the spatial heat sum refer to the same common radius. -/
noncomputable section
namespace UV.ThermalPair
open Real MeasureTheory UV.SectorPlane ContinuousLinearMap
open scoped ComplexInnerProductSpace InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Norm bound for a field with the canonical anticommutator of one smeared
fermion. No restriction on fermion occupation or the chosen field state. -/
theorem car_field_norm (A : H →L[ℂ] H) {s : ℝ} (hs : 0≤s)
    (car : A.adjoint.comp A + A.comp A.adjoint = (s:ℂ) • ContinuousLinearMap.id ℂ H) :
    ‖A‖ ≤ sqrt s ∧ ‖A.adjoint‖ ≤ sqrt s := by
  have cap (x : H) : ‖A x‖^2 + ‖A.adjoint x‖^2 = s*‖x‖^2 := by
    rw [apply_norm_sq_eq_inner_adjoint_right (𝕜 := ℂ) A,
      apply_norm_sq_eq_inner_adjoint_right (𝕜 := ℂ) A.adjoint,adjoint_adjoint]
    change (inner ℂ x ((A.adjoint.comp A) x)).re + (inner ℂ x ((A.comp A.adjoint) x)).re = _
    rw [←Complex.add_re,←inner_add_right,←ContinuousLinearMap.add_apply,car]
    change (inner ℂ x ((s:ℂ) • x)).re = _
    rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact congrArg (s*·) (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hA : ‖A‖ ≤ sqrt s := by
    apply A.opNorm_le_bound (sqrt_nonneg _)
    intro x
    have h := cap x
    nlinarith [sq_nonneg (‖A.adjoint x‖),norm_nonneg (A x),sqrt_nonneg s,norm_nonneg x,
      mul_nonneg (sqrt_nonneg s) (norm_nonneg x),show (sqrt s*‖x‖)^2=s*‖x‖^2 by rw [mul_pow,sq_sqrt hs]]
  exact ⟨hA,by simpa using hA⟩

/-- The creation part of the printed spin-one current, followed by its
Hermitian conjugate in current_norm. B and D annihilate the two species. -/
def pairCreation (u : UnitVector ChargeSpatialMomentum) (B D : Fin 2 → H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ a, ∑ b, spinPair u a b • (B a).adjoint.comp (D b).adjoint

theorem current_norm (u : UnitVector ChargeSpatialMomentum) (B D : Fin 2 → H →L[ℂ] H)
    {s : ℝ} (hs : 0≤s) (hb : ∀ a, (B a).adjoint.comp (B a)+(B a).comp (B a).adjoint =
      (s:ℂ) • ContinuousLinearMap.id ℂ H)
    (hd : ∀ a, (D a).adjoint.comp (D a)+(D a).comp (D a).adjoint =
      (s:ℂ) • ContinuousLinearMap.id ℂ H) :
    let J := pairCreation u B D
    ‖J+J.adjoint‖^2 ≤ 32*s^2 := by
  intro J
  have weight := unit_spin_pair_weight u
  change ∑ a : Fin 2, ∑ b : Fin 2, Complex.normSq (spinPair u a b) = 2 at weight
  simp only [←Complex.sq_norm,Fin.sum_univ_two] at weight
  let W := fun (a b : Fin 2) => ‖spinPair u a b‖
  let S := ∑ a : Fin 2, ∑ b : Fin 2, W a b
  have cauchy : S^2 ≤ 8 := by
    dsimp [S,W]
    rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
    nlinarith [sq_nonneg (‖spinPair u 0 0‖ - ‖spinPair u 0 1‖),
      sq_nonneg (‖spinPair u 1 0‖ - ‖spinPair u 1 1‖),
      sq_nonneg ((‖spinPair u 0 0‖ + ‖spinPair u 0 1‖)-(‖spinPair u 1 0‖+‖spinPair u 1 1‖))]
  have term (a b : Fin 2) : ‖spinPair u a b • (B a).adjoint.comp (D b).adjoint‖ ≤ W a b*s := by
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (opNorm_comp_le _ _).trans ((mul_le_mul (car_field_norm (B a) hs (hb a)).2
      (car_field_norm (D b) hs (hd b)).2 (norm_nonneg _) (sqrt_nonneg _)).trans_eq (mul_self_sqrt hs))
  have bound : ‖J‖ ≤ S*s := by
    dsimp only [J,pairCreation,S]
    rw [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro a _
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => term a b)
  have hJ : ‖J+J.adjoint‖ ≤ 2*(S*s) := by
    have h := norm_add_le J J.adjoint
    rw [adjoint.norm_map] at h
    linarith only [h,bound]
  calc
    _ ≤ (2*(S*s))^2 := pow_le_pow_left₀ (norm_nonneg _) hJ _
    _ ≤ 32*s^2 := by nlinarith only [mul_le_mul_of_nonneg_right cauchy (sq_nonneg s)]

/-- Equal-position field CAR coefficient for one smeared spin/species slot. The Fourier heat weight appears twice at the same
endpoint. V is the spatial volume for the normalization of the modes. -/
def heatCAR (d V κ r : ℝ) := (∑' k : OrderedHopWinding,
  exp (-(2*κ*r)*‖orderedTorusMomentum (fun _ => d) k‖^2))/V

theorem heat_car_current_budget {d V κ : ℝ} (hd : 0<d) (hV : 0<V) (hκ : 0<κ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Set.Ioc (0:ℝ) 1, ∀ u : UnitVector ChargeSpatialMomentum,
      ∀ B D : Fin 2 → H →L[ℂ] H,
      (∀ a, (B a).adjoint.comp (B a)+(B a).comp (B a).adjoint =
        (heatCAR d V κ r:ℂ) • ContinuousLinearMap.id ℂ H) →
      (∀ a, (D a).adjoint.comp (D a)+(D a).comp (D a).adjoint =
        (heatCAR d V κ r:ℂ) • ContinuousLinearMap.id ℂ H) →
      let J := pairCreation u B D
      ‖J + J.adjoint‖^2 ≤ C/r^3 := by
  obtain ⟨K,hK,budget⟩ := ordered_torus_gaussian_shift (δ := fun _ => d) (fun _ => hd)
    (a := 2*κ) (by positivity)
  refine ⟨32*(K/V)^2,by positivity,?_⟩
  intro r hr u B D hB hD J
  have nonneg : 0≤heatCAR d V κ r := div_nonneg (tsum_nonneg fun _ => (exp_pos _).le) hV.le
  have H' := (budget r hr.1 hr.2 0).2
  simp only [add_zero] at H'
  have hi : heatCAR d V κ r ≤ (K/V)*(sqrt r)⁻¹^3 := by
    exact (div_le_div_of_nonneg_right H' hV.le).trans_eq (by ring)
  apply (current_norm u B D nonneg hB hD).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg hi 2) (by norm_num : 0≤(32:ℝ))).trans_eq
  rw [mul_pow,←pow_mul,show 3*2=2*3 by norm_num,pow_mul,inv_pow,sq_sqrt hr.1.le]
  ring

omit [CompleteSpace H] in
/-- Completing the square in the actual real unit mode coordinates. The
two vectors are the annihilation row and the corresponding current row on
one and the same state. A finite field-energy expectation and square-summable
current coefficients give an absolutely convergent interaction form. -/
theorem magnetic_form_bound {ι : Type*} {r : ℝ} (hr : 0≤r) (g : ℝ)
    (k : ι → ℝ) (hk : ∀ j, 0≤k j) (a J : ι → H)
    (ha : Summable (fun j => k j*‖a j‖^2)) (hJ : Summable (fun j => ‖J j‖^2)) :
    let W := fun j => sqrt 2*g*exp (-r*k j)*sqrt (k j)*(⟪a j,J j⟫).re
    Summable (fun j => |W j|) ∧
      |∑' j, W j| ≤ (∑' j, k j*‖a j‖^2)/2+g^2*(∑' j, ‖J j‖^2) := by
  intro W
  let M := fun j => (k j*‖a j‖^2)/2+g^2*‖J j‖^2
  have hm : Summable M := (ha.div_const 2).add (hJ.mul_left _)
  have point (j) : |W j| ≤ M j := by
    have fade := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (hk j))
    have innerbound : |(⟪a j,J j⟫).re| ≤ ‖a j‖*‖J j‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    let x := sqrt (k j)*‖a j‖
    let y := sqrt 2*|g| *‖J j‖
    have x2 : x^2=k j*‖a j‖^2 := by dsimp [x]; rw [mul_pow,sq_sqrt (hk j)]
    have y2 : y^2=2*g^2*‖J j‖^2 := by dsimp [y]; rw [mul_pow,mul_pow,sq_sqrt (by norm_num),sq_abs]
    have upper : |W j| ≤ x*y := by
      dsimp [W,x,y]
      simp only [abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_pos (exp_pos _)]
      calc
        _ ≤ sqrt 2*|g| *1*sqrt (k j)*(‖a j‖*‖J j‖) := by gcongr
        _ = _ := by ring
    apply upper.trans
    dsimp only [M]
    nlinarith only [sq_nonneg (x-y),x2,y2]
  have habs := hm.of_nonneg_of_le (fun j => abs_nonneg (W j)) point
  refine ⟨habs,?_⟩
  have hsum : (∑' j,M j)=(∑' j,k j*‖a j‖^2)/2+g^2*(∑' j,‖J j‖^2) := by
    rw [show M = fun j => (k j*‖a j‖^2)/2+g^2*‖J j‖^2 from rfl,
      (ha.div_const 2).tsum_add (hJ.mul_left _),tsum_div_const,tsum_mul_left]
  calc
    |∑' j,W j| ≤ ∑' j, |W j| := by
      have hw : Summable (fun j => ‖W j‖) := by simpa [Real.norm_eq_abs] using habs
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hw
    _ ≤ _ := (habs.tsum_le_tsum point hm).trans_eq hsum

end UV.ThermalPair
