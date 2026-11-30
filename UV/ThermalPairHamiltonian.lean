import UV.ThermalPairGibbsMoments
import Mathlib.Algebra.Lie.OfAssociative

/-! The Hamiltonian of one real transverse standing mode on its common
invariant domain. The remainder contains the other modes and can absorb the
constant from normal ordering. The physical coupling is g k exp(−r k). -/
noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

def standingHamiltonian (R A P J : Module.End ℂ D) (k c : ℝ) : Module.End ℂ D :=
  (2:ℂ)⁻¹ • (P^2+((k^2:ℝ):ℂ) • A^2) + R + (c:ℂ) • (A*J)

/-- The magnetic coupling is symmetric on the common domain; self-adjoint
realization is a further domain question. -/
theorem standing_symmetric (R A P J : Module.End ℂ D) (k c : ℝ)
    (hr : R.IsSymmetric) (ha : A.IsSymmetric) (hp : P.IsSymmetric) (hj : J.IsSymmetric)
    (hAJ : Commute A J) : (standingHamiltonian R A P J k c).IsSymmetric := by
  apply LinearMap.IsSymmetric.add _ (.smul (Complex.conj_ofReal c) (ha.mul_of_commute hj hAJ))
  exact (LinearMap.IsSymmetric.smul (by simp only [map_inv₀,map_ofNat]) ((hp.pow 2).add (.smul (Complex.conj_ofReal _) (ha.pow 2)))).add hr

private theorem product_bracket (X Y Z : Module.End ℂ D) :
    ⁅X*Y,Z⁆ = X* ⁅Y,Z⁆ + ⁅X,Z⁆ *Y := by simp only [Ring.lie_def]; noncomm_ring

/-- The oscillator equations follow by expanding the linear magnetic
interaction with the four canonical and spectator commutations. -/
theorem standing_equations (R A P J : Module.End ℂ D) (k c : ℝ)
    (can : ⁅A,P⁆ = Complex.I • 1) (rA : Commute R A) (rP : Commute R P)
    (jA : Commute J A) (jP : Commute J P) :
    let H := standingHamiltonian R A P J k c
    H.comp A-A.comp H = (-Complex.I) • P ∧
      H.comp P-P.comp H = Complex.I • (((k^2:ℝ):ℂ) • A+(c:ℂ) • J) := by
  intro H
  change ⁅H,A⁆ = _ ∧ ⁅H,P⁆ = _
  have anti : ⁅P,A⁆ = (-Complex.I) • 1 := by rw [←lie_skew P A,can,neg_smul]
  have zero (B C : Module.End ℂ D) (comm : Commute B C) : ⁅B,C⁆=0 :=
    sub_eq_zero.mpr comm.eq
  simp only [H,standingHamiltonian,pow_two,add_lie,smul_lie,product_bracket,lie_self,
    can,anti,zero _ _ rA,zero _ _ rP,zero _ _ jA,zero _ _ jP,mul_zero,zero_mul,zero_add,
    add_zero,smul_zero,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_one,one_mul]
  constructor
  · rw [←add_smul,smul_smul]; congr 1; ring
  · rw [←add_smul,smul_smul,smul_smul,smul_smul,smul_add,smul_smul,smul_smul]
    congr 1 <;> congr 1 <;> ring

/-- The same linear interaction gives the double commutator that acts on
each photon/current energy transition, with its actual sign. -/
theorem standing_double_commutator (R A P J : Module.End ℂ D) (k c : ℝ)
    (can : ⁅A,P⁆ = Complex.I • 1) (rA : Commute R A) (rP : Commute R P)
    (jA : Commute J A) (jP : Commute J P) :
    let H := standingHamiltonian R A P J k c
    let B := H.comp A-A.comp H
    H.comp B-B.comp H=((k^2:ℝ):ℂ) • A+(c:ℂ) • J := by
  intro H B
  obtain ⟨X,Y⟩ := standing_equations R A P J k c can rA rP jA jP
  change ⁅H,P⁆ = _ at Y
  change ⁅H,B⁆ = _
  change B = _ at X
  rw [X,lie_smul,Y,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

/-- A lower bound for the spectator form and a bound on the current give
control of both oscillator energies by the full Hamiltonian form. The cost
is explicit and quadratic in the coupling. -/
theorem standing_energy_form (R A P J : Module.End ℂ D) {k : ℝ} (hk : 0<k) (c : ℝ)
    (ha : A.IsSymmetric) (hp : P.IsSymmetric) (u : D) (B M : ℝ)
    (hr : -B ≤ (⟪u,R u⟫).re) (hj : ‖J u‖ ≤ M) :
    (k^2*‖A u‖^2+‖P u‖^2)/4 ≤
      (⟪u,standingHamiltonian R A P J k c u⟫).re+B+(abs c*M/k)^2 := by
  have sq (S : Module.End ℂ D) (h : S.IsSymmetric) : (⟪u,(S^2) u⟫).re = ‖S u‖^2 := by
    rw [pow_two,Module.End.mul_apply,←h]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (S u)).symm
  have cross : |c*(⟪A u,J u⟫).re| ≤ abs c*(‖A u‖*M) := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg _)))
  have young : abs c*(‖A u‖*M) ≤ (k^2*‖A u‖^2)/4+(abs c*M/k)^2 := calc
    _ = (k*‖A u‖)*(abs c*M/k) := by field_simp
    _ ≤ _ := by nlinarith [sq_nonneg (k*‖A u‖/2-abs c*M/k)]
  have lower := (abs_le.mp (cross.trans young)).1
  have value : (⟪u,standingHamiltonian R A P J k c u⟫).re =
      (‖P u‖^2+k^2*‖A u‖^2)/2+(⟪u,R u⟫).re+c*(⟪A u,J u⟫).re := by
    simp only [standingHamiltonian,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,
      inner_smul_right,Complex.add_re,Complex.re_ofReal_mul,Module.End.mul_apply,←ha u (J u)]
    rw [show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹:ℝ):ℂ) by norm_num]
    rw [Complex.re_ofReal_mul,Complex.add_re,Complex.re_ofReal_mul,sq P hp,sq A ha]
    ring
  rw [value]
  linarith [sq_nonneg ‖P u‖]

/-- The photon measure of the explicit standing-mode Hamiltonian, using
its own Gibbs partition. The form and both oscillator equations are derived
on the stated spectral domain. -/
theorem standing_photon_weight {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [Nonempty ι] (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D)
    (basis : ∀ i, embed (u i)=b i) (R A P J : Module.End ℂ D)
    (hr : R.IsSymmetric) (ha : A.IsSymmetric) (hp : P.IsSymmetric) (hj : J.IsSymmetric)
    {β k : ℝ} (hβ : 0<β) (hk : 0<k) (c : ℝ)
    (can : ⁅A,P⁆ = Complex.I • 1) (rA : Commute R A) (rP : Commute R P)
    (jA : Commute J A) (jP : Commute J P)
    (E : ι → ℝ) (eig : ∀ i, standingHamiltonian R A P J k c (u i)=(E i:ℂ) • u i)
    {B M : ℝ} (rest : ∀ i, -B ≤ (⟪u i,R (u i)⟫).re) (current : ∀ i, ‖J (u i)‖≤M)
    (half : Summable (fun i => exp (-(β/2)*E i))) :
    let Z := ∑' i, exp (-β*E i)
    let ρ := gibbsSpectrum β Z E (fun i j => ⟪u i,A (u j)⟫)
    ρ univ=1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ)=k^2 ∧
      ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2)) := by
  classical
  obtain ⟨hx,hy⟩ := standing_equations R A P J k c can rA rP jA jP
  apply photon_weight_from_oscillator_energy embed b u basis (standingHamiltonian R A P J k c) A P J
    (standing_symmetric R A P J k c hr ha hp hj jA.symm) ha hp E eig hβ hk.ne'
    (show (0:ℝ)<1/4 by norm_num) c hx hy can jP.symm.eq current
    (C := B+(abs c*M/k)^2) _ half
  intro i
  have z := standing_energy_form R A P J hk c ha hp (u i) B M (rest i) (current i)
  have hi : ⟪u i,u i⟫=(1:ℂ) := by
    rw [←embed.inner_map_map,basis,orthonormal_iff_ite.mp b.orthonormal]; simp
  rw [eig,inner_smul_right,hi,mul_one,Complex.ofReal_re] at z
  linarith only [z]

end UV.ThermalPair
