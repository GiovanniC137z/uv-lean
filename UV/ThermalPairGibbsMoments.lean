import UV.ThermalPairContactTrace
import UV.ThermalPairForm

/-! From the oscillator energy form and the bounded magnetic current to
the Gibbs graph norms of the two canonical contacts. -/
noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace ENNReal

variable {D K ι : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A finite partition at half inverse temperature pays for one power
of the shifted energy at the requested inverse temperature. -/
theorem shifted_gibbs_moment {β C : ℝ} (hβ : 0<β) (E : ι → ℝ) (lower : ∀ i, 0≤E i+C)
    (half : Summable (fun i => exp (-(β/2)*E i))) :
    Summable (fun i => exp (-β*E i)) ∧ Summable (fun i => exp (-β*E i)*(E i+C)) := by
  let W := fun i => exp (β*C/2)*exp (-(β/2)*E i)
  have summ : Summable W := half.mul_left _
  have bound (i : ι) : exp (-β*E i)*(1+β/2*(E i+C)) ≤ W i := by
    calc
      _ ≤ exp (-β*E i)*exp (β/2*(E i+C)) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        simpa only [add_comm] using add_one_le_exp (β/2*(E i+C))
      _ = _ := by dsimp only [W]; rw [←exp_add,←exp_add]; congr 1; ring
  constructor
  · apply summ.of_nonneg_of_le (fun i => (exp_pos _).le)
    intro i
    apply le_trans _ (bound i)
    exact le_mul_of_one_le_right (exp_pos _).le (by nlinarith [mul_nonneg (show 0≤β/2 by positivity) (lower i)])
  · apply (summ.mul_left (2/β)).of_nonneg_of_le (fun i => mul_nonneg (exp_pos _).le (lower i))
    intro i
    calc
      _ = (2/β)*(exp (-β*E i)*(β/2*(E i+C))) := by field_simp
      _ ≤ (2/β)*W i := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ (bound i)
        exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

/-- The two graph-norm moments for a nonzero transverse mode follow from
its oscillator energy bound, the velocity and force equations, a bounded
current on unit energy eigenvectors and the half-temperature trace. -/
theorem oscillator_gibbs_moments
    (H A P J : D →ₗ[ℂ] D) (u : ι → D) (E : ι → ℝ) {β Z k a C B : ℝ}
    (hβ : 0<β) (hZ : 0<Z) (hk : k≠0) (ha : 0<a) (c : ℝ)
    (position : H.comp A-A.comp H = (-Complex.I) • P)
    (momentum : H.comp P-P.comp H = Complex.I • (((k^2:ℝ):ℂ) • A+(c:ℂ) • J))
    (current : ∀ i, ‖J (u i)‖≤B)
    (form : ∀ i, a*(k^2*‖A (u i)‖^2+‖P (u i)‖^2)≤E i+C)
    (half : Summable (fun i => exp (-(β/2)*E i))) :
    Summable (fun i => (exp (-β*E i)/Z)*(‖A (u i)‖^2+‖(H.comp A-A.comp H) (u i)‖^2)) ∧
    Summable (fun i => (exp (-β*E i)/Z)*(‖P (u i)‖^2+‖(H.comp P-P.comp H) (u i)‖^2)) := by
  let p := fun i => exp (-β*E i)/Z
  have p0 (i : ι) : 0≤p i := (div_pos (exp_pos _) hZ).le
  have lo (i : ι) : 0≤E i+C := (mul_nonneg ha.le (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))).trans (form i)
  obtain ⟨s0,s1⟩ := shifted_gibbs_moment hβ E lo half
  have sp : Summable p := s0.div_const _
  have sE : Summable (fun i => p i*(E i+C)) := by
    apply (s1.div_const Z).congr
    intro i; dsimp [p]; ring
  have x (i : ι) : ‖A (u i)‖^2 ≤ (a*k^2)⁻¹*(E i+C) := by
    rw [←div_eq_inv_mul,le_div_iff₀ (mul_pos ha (sq_pos_of_ne_zero hk))]
    nlinarith only [form i,mul_nonneg ha.le (sq_nonneg ‖P (u i)‖)]
  have v (i : ι) : ‖P (u i)‖^2 ≤ a⁻¹*(E i+C) := by
    rw [←div_eq_inv_mul,le_div_iff₀ ha]
    nlinarith only [form i,mul_nonneg ha.le (mul_nonneg (sq_nonneg k) (sq_nonneg ‖A (u i)‖))]
  have sx : Summable (fun i => p i*‖A (u i)‖^2) := by
    apply (sE.mul_left ((a*k^2)⁻¹)).of_nonneg_of_le (fun i => mul_nonneg (p0 i) (sq_nonneg _))
    intro i
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (x i) (p0 i)
  have sv : Summable (fun i => p i*‖P (u i)‖^2) := by
    apply (sE.mul_left a⁻¹).of_nonneg_of_le (fun i => mul_nonneg (p0 i) (sq_nonneg _))
    intro i
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (v i) (p0 i)
  have force (i : ι) : ‖(H.comp P-P.comp H) (u i)‖^2 ≤
      2*k^4*‖A (u i)‖^2 + 2*c^2*B^2 := by
    rw [momentum,LinearMap.smul_apply,norm_smul,Complex.norm_I,one_mul]
    simp only [LinearMap.add_apply,LinearMap.smul_apply]
    have h := norm_add_le (((k^2:ℝ):ℂ) • A (u i)) ((c:ℂ) • J (u i))
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg k)] at h
    have t := h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (current i) (abs_nonneg _)) _)
    have bound := pow_le_pow_left₀ (norm_nonneg _) t 2
    nlinarith only [bound,sq_nonneg (k^2*‖A (u i)‖- |c| * B),
      show (|c| * B)^2=c^2*B^2 by rw [mul_pow,sq_abs]]
  constructor
  · simp only [position,LinearMap.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul,mul_add]
    exact sx.add sv
  · have sf : Summable (fun i => p i*‖(H.comp P-P.comp H) (u i)‖^2) := by
      apply ((sx.mul_left (2*k^4)).add (sp.mul_right (2*c^2*B^2))).of_nonneg_of_le
        (fun i => mul_nonneg (p0 i) (sq_nonneg _))
      intro i
      simpa only [mul_add,mul_left_comm] using mul_le_mul_of_nonneg_left (force i) (p0 i)
    simpa only [mul_add] using sv.add sf


/-- For the actual partition function, the core oscillator equations and
the energy-form hypotheses suffice for mass one, mean squared carrier frequency
`k²`, and every low-energy spectral window. -/
theorem photon_weight_from_oscillator_energy [Nonempty ι]
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (H A P J : D →ₗ[ℂ] D) (hs : H.IsSymmetric) (hA : A.IsSymmetric) (hP : P.IsSymmetric)
    (E : ι → ℝ) (eig : ∀ i, H (u i)=(E i : ℂ) • u i)
    {β k a C B : ℝ} (hβ : 0<β) (hk : k≠0) (ha : 0<a) (c : ℝ)
    (position : H.comp A-A.comp H = (-Complex.I) • P)
    (momentum : H.comp P-P.comp H = Complex.I • (((k^2:ℝ):ℂ) • A+(c:ℂ) • J))
    (canonical : A.comp P-P.comp A = Complex.I • LinearMap.id)
    (commute : P.comp J=J.comp P)
    (current : ∀ i, ‖J (u i)‖≤B)
    (form : ∀ i, a*(k^2*‖A (u i)‖^2+‖P (u i)‖^2)≤E i+C)
    (half : Summable (fun i => exp (-(β/2)*E i))) :
    let Z := ∑' i, exp (-β*E i)
    let ρ := gibbsSpectrum β Z E (fun i j => ⟪u i,A (u j)⟫)
    ρ univ=1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ)=k^2 ∧
      ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2)) := by
  intro Z
  have lower (i : ι) : 0≤E i+C :=
    (mul_nonneg ha.le (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))).trans (form i)
  have summ := (shifted_gibbs_moment hβ E lower half).1
  have zpos : 0<Z := summ.tsum_pos (fun i => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _)
  obtain ⟨mA,mP⟩ := oscillator_gibbs_moments H A P J u E hβ zpos hk ha c position momentum current form half
  exact photon_weight_on_canonical_core embed b u basis H A P J hs hA hP E eig hβ zpos hk c
    summ.hasSum position momentum canonical commute mA mP

/-- The finite-torus comparison `H ≥ H₀/2 − cost` supplies the
half-temperature input from the free Fock trace at `β/4`. -/
theorem half_gibbs_from_free_form [CompleteSpace K]
    (b : HilbertBasis FreeOccupation ℂ K) (v : HilbertBasis ι ℂ K)
    {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m) (cost : ℝ) (E : ι → ℝ)
    (dom : ∀ i, Summable (fun j => ‖⟪b j,v i⟫‖^2*freeEnergy d m j))
    (form : ∀ i, (∑' j, ‖⟪b j,v i⟫‖^2*freeEnergy d m j)/2-cost ≤ E i) :
    Summable (fun i => exp (-(β/2)*E i)) := by
  let F := fun j => freeEnergy d m j/2
  have sf : Summable (fun j => exp (-(β/2)*F j)) := by
    apply (free_reference_gibbs hd hm (show 0<β/4 by positivity)).congr
    intro j; dsimp [F]; congr 1; ring
  have rows (i : ι) : Summable (fun j => ‖⟪b j,v i⟫‖^2*F j) := by
    apply ((dom i).div_const 2).congr
    intro j; dsimp [F]; ring
  apply (thermal_trace_of_form b v (show 0<β/2 by positivity) cost F E sf rows _).1
  intro i
  convert form i using 2
  dsimp [F]
  simp_rw [mul_div_assoc']
  rw [tsum_div_const]


end UV.ThermalPair
