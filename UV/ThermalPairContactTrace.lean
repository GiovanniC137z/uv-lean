import UV.ThermalPairSumRules
import UV.ThermalPairDiagonalContact

/-! Thermal photon sum rules from equal-time contacts on a common spectral
core, with the absolute Gibbs trace bounds needed to rearrange the series. -/
noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory MeasureTheory.Measure
open scoped ComplexInnerProductSpace ENNReal

variable {D K ι : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The measure on squared carrier frequencies contains only nonstatic transitions,
including when several transitions have the same frequency gap. -/
theorem gibbs_positive_energy (β Z : ℝ) (E : ι → ℝ) (A : ι → ι → ℂ) :
    ∀ᵐ s ∂gibbsSpectrum β Z E A, 0 < s := by
  apply (ae_sum_iff' measurableSet_Ioi).2
  intro z
  apply ae_smul_measure
  exact (ae_dirac_iff measurableSet_Ioi).2 (sq_pos_of_pos (sub_pos.mpr z.property))

/-- The linear magnetic coupling has the unit position contact and exactly
the free squared-frequency momentum contact on the canonical core. -/
theorem magnetic_canonical_contacts (H A P J : D →ₗ[ℂ] D) (k c : ℝ)
    (position : H.comp A-A.comp H = (-Complex.I) • P)
    (momentum : H.comp P-P.comp H = Complex.I • (((k^2:ℝ):ℂ) • A+(c:ℂ) • J))
    (canonical : A.comp P-P.comp A = Complex.I • LinearMap.id)
    (commute : P.comp J=J.comp P) :
    A.comp (H.comp A-A.comp H)-(H.comp A-A.comp H).comp A = LinearMap.id ∧
    P.comp (H.comp P-P.comp H)-(H.comp P-P.comp H).comp P = ((k^2:ℝ):ℂ) • LinearMap.id := by
  rw [position,momentum]
  constructor
  · ext v
    have h := LinearMap.congr_fun canonical v
    change A (P v)-P (A v)=Complex.I • v at h
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,
      ←smul_sub, h,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,LinearMap.id_apply]
  · ext v
    have h := LinearMap.congr_fun canonical v
    change A (P v)-P (A v)=Complex.I • v at h
    have j := LinearMap.congr_fun commute v
    change P (J v)=J (P v) at j
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.add_apply,
      map_smul,map_add,j,←smul_sub,LinearMap.id_apply,add_sub_add_right_eq_sub]
    rw [←neg_sub (A (P v)),h,smul_neg,smul_neg,smul_comm Complex.I,smul_smul,smul_smul,mul_assoc,Complex.I_mul_I,
      mul_neg_one,neg_smul,neg_neg]

/-- On the common spectral core, the normalized position and momentum contact
expectations give the complete positive-mass spectral window of the photon.
The assumptions on the joint Gibbs series justify exchanging the trace sums. -/
theorem photon_weight_from_contacts
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (H A P : D →ₗ[ℂ] D) (hs : H.IsSymmetric) (ha : A.IsSymmetric) (hp : P.IsSymmetric)
    (E : ι → ℝ) (eig : ∀ i, H (u i)=(E i : ℂ) • u i)
    {β Z k : ℝ} (hβ : 0<β) (hZ : 0<Z) (hk : k ≠ 0)
    (hGibbs : HasSum (fun i => exp (-β*E i)) Z)
    (momentum : H.comp A-A.comp H = (-Complex.I) • P)
    (xContact : ∀ i, (⟪u i,(A.comp (H.comp A-A.comp H)-(H.comp A-A.comp H).comp A) (u i)⟫).re=1)
    (pContact : ∀ i, (⟪u i,(P.comp (H.comp P-P.comp H)-(H.comp P-P.comp H).comp P) (u i)⟫).re=k^2)
    (sum₀ : Summable (contactEntry β Z E (fun i j => ⟪u i,A (u j)⟫) 0))
    (sum₁ : Summable (contactEntry β Z E (fun i j => ⟪u i,A (u j)⟫) 1)) :
    let ρ := gibbsSpectrum β Z E (fun i j => ⟪u i,A (u j)⟫)
    ρ univ = 1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ)=k^2 ∧
      ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2)) := by
  intro ρ
  let x := fun i j => ⟪u i,A (u j)⟫
  have herm (i j) : ‖x j i‖ = ‖x i j‖ := by
    dsimp [x]; rw [norm_inner_symm,ha]
  have rows₀ (i : ι) : (∑' j, contactEntry β Z E x 0 (i,j))=exp (-β*E i)/Z := by
    have h := (diagonal_contact_hasSum embed b u basis H A hs ha E eig i).mul_left (exp (-β*E i)/Z)
    rw [xContact i] at h
    simpa only [contactEntry,x,pow_zero,mul_one] using h.tsum_eq
  have rows₁ (i : ι) : (∑' j, contactEntry β Z E x 1 (i,j))=exp (-β*E i)/Z*k^2 := by
    have h := (momentum_contact_hasSum embed b u basis H A P hs hp E eig momentum i).mul_left (exp (-β*E i)/Z)
    rw [pContact] at h
    exact ((h.congr_fun (g := fun j => contactEntry β Z E x 1 (i,j)) (fun j => by
      dsimp [contactEntry,x]; ring))).tsum_eq
  have norm : HasSum (fun i => exp (-β*E i)/Z) 1 := by
    simpa [div_self hZ.ne'] using hGibbs.div_const Z
  have zero : (∑' p, contactEntry β Z E x 0 p)=1 := by
    exact sum₀.tsum_prod.trans ((tsum_congr rows₀).trans norm.tsum_eq)
  have one : (∑' p, contactEntry β Z E x 1 p)=k^2 := by
    exact sum₁.tsum_prod.trans ((tsum_congr rows₁).trans (by simpa using (norm.mul_right (k^2)).tsum_eq))
  obtain ⟨mass,mom⟩ := gibbs_contact_sum_rules hβ hZ E x herm sum₀ sum₁ zero one
  have pos := gibbs_positive_energy β Z E x
  have nonneg := pos.mono fun s h => le_of_lt h
  have hi : Integrable (fun s : ℝ => s) ρ := ⟨measurable_id.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal nonneg).2 (mom.trans_lt ENNReal.ofReal_lt_top)⟩
  have mean : (∫ s, s ∂ρ)=k^2 := by
    have z := (ofReal_integral_eq_lintegral_ofReal hi nonneg).trans mom
    have hn : 0 ≤ ∫ s : ℝ, s ∂ρ := integral_nonneg_of_ae nonneg
    exact (ENNReal.ofReal_eq_ofReal_iff hn (sq_nonneg k)).mp z
  exact ⟨mass,hi,mean,low_energy_fraction ρ hk mass pos hi mean⟩

/-- The four canonical core equations and two thermal graph-norm bounds
imply the exact photon sum rules and the low-energy fraction. This uses the
same Gibbs spectrum for the two contacts and every threshold Λ. -/
theorem photon_weight_on_canonical_core
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (H A P J : D →ₗ[ℂ] D) (hs : H.IsSymmetric) (ha : A.IsSymmetric) (hp : P.IsSymmetric)
    (E : ι → ℝ) (eig : ∀ i, H (u i)=(E i : ℂ) • u i)
    {β Z k : ℝ} (hβ : 0<β) (hZ : 0<Z) (hk : k ≠ 0) (c : ℝ)
    (hGibbs : HasSum (fun i => exp (-β*E i)) Z)
    (position : H.comp A-A.comp H = (-Complex.I) • P)
    (momentum : H.comp P-P.comp H = Complex.I • (((k^2:ℝ):ℂ) • A+(c:ℂ) • J))
    (canonical : A.comp P-P.comp A = Complex.I • LinearMap.id)
    (commute : P.comp J=J.comp P)
    (mA : Summable fun i => (exp (-β*E i)/Z)*(‖A (u i)‖^2+‖(H.comp A-A.comp H) (u i)‖^2))
    (mP : Summable fun i => (exp (-β*E i)/Z)*(‖P (u i)‖^2+‖(H.comp P-P.comp H) (u i)‖^2)) :
    let ρ := gibbsSpectrum β Z E (fun i j => ⟪u i,A (u j)⟫)
    ρ univ=1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ)=k^2 ∧
      ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2)) := by
  classical
  obtain ⟨X,Y⟩ := magnetic_canonical_contacts H A P J k c position momentum canonical commute
  have uu (i) : ⟪u i,u i⟫=(1:ℂ) := by
    rw [←embed.inner_map_map,basis,orthonormal_iff_ite.mp b.orthonormal]; simp
  have hweight (i) : 0≤exp (-β*E i)/Z := (div_pos (exp_pos _) hZ).le
  apply photon_weight_from_contacts embed b u basis H A P hs ha hp E eig hβ hZ hk hGibbs position
  · intro i; simp only [X,LinearMap.id_apply,uu,Complex.one_re]
  · intro i; simp only [Y,LinearMap.smul_apply,LinearMap.id_apply,inner_smul_right,uu,mul_one,
      Complex.ofReal_re]
  · apply (position_contact_summable embed b u basis H A hs ha E eig _ hweight mA).congr
    intro z; simp [contactEntry]
  · apply (momentum_contact_summable embed b u basis H A P hs hp E eig _ hweight position mP).congr
    intro z
    dsimp [contactEntry]; ring

end UV.ThermalPair
