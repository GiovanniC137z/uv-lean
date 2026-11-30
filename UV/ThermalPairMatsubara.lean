import UV.ThermalPairDysonMeasure
import UV.ThermalPairLehmann

/-! Connected thermal-circle Dyson covariance for the standing-mode
Hamiltonian. Both time-ordered correlators use its full ordered-pair Gibbs
sum, its eigenvectors and its partition function. -/

noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace

variable {D K ι : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- At every positive Matsubara index the connected position and current
Fourier coefficients of the same standing Hamiltonian obey the exact Dyson
identity. Both sine components vanish. Arbitrary constant disconnected
subtractions are permitted, including when the coupling is zero. -/
theorem standing_matsubara_dyson [Nonempty ι]
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D)
    (basis : ∀ i, embed (u i)=b i) (R A P J : Module.End ℂ D)
    (hr : R.IsSymmetric) (ha : A.IsSymmetric) (hp : P.IsSymmetric) (hj : J.IsSymmetric)
    {β k : ℝ} (hβ : 0<β) (hk : 0<k) (c : ℝ)
    (can : ⁅A,P⁆ = Complex.I • 1) (rA : Commute R A) (rP : Commute R P)
    (jA : Commute J A) (jP : Commute J P)
    (E : ι → ℝ) (eig : ∀ i, standingHamiltonian R A P J k c (u i)=(E i:ℂ) • u i)
    {B M : ℝ} (rest : ∀ i, -B ≤ (⟪u i,R (u i)⟫).re) (current : ∀ i, ‖J (u i)‖≤M)
    (half : Summable (fun i => exp (-(β/2)*E i))) (dA dJ : ℝ) (n : ℕ) :
    let Z := ∑' i, exp (-β*E i)
    let ν := (2*π/β)*((n:ℝ)+1)
    let C₀ := (ν^2+k^2)⁻¹
    let a := fun t => heatTwoPoint β Z E (fun i j => ⟪u i,A (u j)⟫) t-dA
    let j := fun t => heatTwoPoint β Z E (fun i j => ⟪u i,J (u j)⟫) t-dJ
    (∫ t in (0:ℝ)..β, a t*cos (ν*t)) =
      C₀ + c^2*C₀^2*(∫ t in (0:ℝ)..β, j t*cos (ν*t)) ∧
    (∫ t in (0:ℝ)..β, a t*sin (ν*t)) = 0 ∧ (∫ t in (0:ℝ)..β, j t*sin (ν*t)) = 0 := by
  classical
  intro Z ν C₀ a j
  letI : Countable ι := countable_univ_iff.mp (by
    apply half.countable_support.mono
    intro i _
    exact (exp_pos _).ne')
  let cost := B+(abs c*M/k)^2
  have form (i : ι) : (k^2*‖A (u i)‖^2+‖P (u i)‖^2)/4 ≤ E i+cost := by
    have bound := standing_energy_form R A P J hk c ha hp (u i) B M (rest i) (current i)
    have hi : ⟪u i,u i⟫=(1:ℂ) := by
      rw [←embed.inner_map_map,basis,orthonormal_iff_ite.mp b.orthonormal]; simp
    rw [eig,inner_smul_right,hi,mul_one,Complex.ofReal_re] at bound
    dsimp [cost]
    linarith only [bound]
  have lower (i : ι) : 0≤E i+cost := le_trans (by positivity) (form i)
  obtain ⟨s₀,s₁⟩ := shifted_gibbs_moment hβ E lower half
  have hZ : 0<Z := s₀.tsum_pos (fun i => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _)
  let p := fun i => exp (-β*E i)/Z
  have pos (i : ι) : 0≤p i := (div_pos (exp_pos _) hZ).le
  have photon : Summable (fun i => p i*‖A (u i)‖^2) := by
    have sm : Summable (fun i => p i*(E i+cost)) := by
      apply (s₁.div_const Z).congr
      intro i; dsimp [p]; ring
    apply (sm.mul_left (4/k^2)).of_nonneg_of_le (fun i => mul_nonneg (pos i) (sq_nonneg _))
    intro i
    have sqb : ‖A (u i)‖^2 ≤ (4/k^2)*(E i+cost) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hk)]
      linarith only [form i,sq_nonneg ‖P (u i)‖,mul_comm (k^2) (‖A (u i)‖^2)]
    calc p i*‖A (u i)‖^2 ≤ p i*((4/k^2)*(E i+cost)) :=
          mul_le_mul_of_nonneg_left sqb (pos i)
      _ = _ := by ring
  have aRows := heat_pair_summable embed b u basis A ha hZ E photon
  have jRows := bounded_current_gibbs_rows embed b u basis J hj current p pos (s₀.div_const Z)
  have swap (X : Module.End ℂ D) (hX : X.IsSymmetric) (i j : ι) :
      ‖⟪u j,X (u i)⟫‖=‖⟪u i,X (u j)⟫‖ := by rw [←hX (u j) (u i),norm_inner_symm]
  have af := connected_lehmann_transform hβ hZ E (fun i j => ⟪u i,A (u j)⟫)
    (swap A ha) aRows dA n
  have jf := connected_lehmann_transform hβ hZ E (fun i j => ⟪u i,J (u j)⟫)
    (swap J hj) jRows dJ n
  have νpos := (positive_matsubara_endpoints hβ n).1
  have dyson := (standing_dyson_covariance embed b u basis R A P J hr ha hp hj hβ hk c
    can rA rP jA jP E eig rest current half (ν^2) (sq_pos_of_pos νpos)).2.2
  refine ⟨?_,af.2,jf.2⟩
  have ac : (∫ t in (0:ℝ)..β, a t*cos (ν*t)) =
      energyResolvent (gibbsSpectrum β Z E (fun i j => ⟪u i,A (u j)⟫)) (ν^2) := af.1
  have jc : (∫ t in (0:ℝ)..β, j t*cos (ν*t)) =
      energyResolvent (gibbsSpectrum β Z E (fun i j => ⟪u i,J (u j)⟫)) (ν^2) := jf.1
  rw [ac,jc]
  exact dyson

/-- The connected standing-mode Dyson identity at every nonzero signed
Matsubara index. Frequency reversal preserves each cosine coefficient and
negates each vanishing sine coefficient. -/
theorem standing_matsubara_dyson_int [Nonempty ι]
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D)
    (basis : ∀ i, embed (u i)=b i) (R A P J : Module.End ℂ D)
    (hr : R.IsSymmetric) (ha : A.IsSymmetric) (hp : P.IsSymmetric) (hj : J.IsSymmetric)
    {β k : ℝ} (hβ : 0<β) (hk : 0<k) (c : ℝ)
    (can : ⁅A,P⁆ = Complex.I • 1) (rA : Commute R A) (rP : Commute R P)
    (jA : Commute J A) (jP : Commute J P)
    (E : ι → ℝ) (eig : ∀ i, standingHamiltonian R A P J k c (u i)=(E i:ℂ) • u i)
    {B M : ℝ} (rest : ∀ i, -B ≤ (⟪u i,R (u i)⟫).re) (current : ∀ i, ‖J (u i)‖≤M)
    (half : Summable (fun i => exp (-(β/2)*E i))) (dA dJ : ℝ) (n : ℤ) (hn : n ≠ 0) :
    let Z := ∑' i, exp (-β*E i)
    let ν := (2*π/β)*(n:ℝ)
    let C₀ := (ν^2+k^2)⁻¹
    let a := fun t => heatTwoPoint β Z E (fun i j => ⟪u i,A (u j)⟫) t-dA
    let j := fun t => heatTwoPoint β Z E (fun i j => ⟪u i,J (u j)⟫) t-dJ
    (∫ t in (0:ℝ)..β, a t*cos (ν*t)) =
      C₀ + c^2*C₀^2*(∫ t in (0:ℝ)..β, j t*cos (ν*t)) ∧
    (∫ t in (0:ℝ)..β, a t*sin (ν*t)) = 0 ∧ (∫ t in (0:ℝ)..β, j t*sin (ν*t)) = 0 := by
  let Z := ∑' i, exp (-β*E i)
  let a := fun t => heatTwoPoint β Z E (fun i j => ⟪u i,A (u j)⟫) t-dA
  let j := fun t => heatTwoPoint β Z E (fun i j => ⟪u i,J (u j)⟫) t-dJ
  let mode := fun ν : ℝ =>
    let C₀ := (ν^2+k^2)⁻¹
    (∫ t in (0:ℝ)..β, a t*cos (ν*t)) = C₀+c^2*C₀^2*(∫ t in (0:ℝ)..β, j t*cos (ν*t)) ∧
    (∫ t in (0:ℝ)..β, a t*sin (ν*t)) = 0 ∧ (∫ t in (0:ℝ)..β, j t*sin (ν*t)) = 0
  have pos (m : ℕ) : mode ((2*π/β)*((m:ℝ)+1)) :=
    standing_matsubara_dyson embed b u basis R A P J hr ha hp hj hβ hk c can rA rP jA jP
      E eig rest current half dA dJ m
  have reflect (ν : ℝ) (h : mode ν) : mode (-ν) := by
    simpa only [mode,neg_sq,neg_mul,cos_neg,sin_neg,mul_neg,intervalIntegral.integral_neg,
      neg_eq_zero] using h
  change mode ((2*π/β)*(n:ℝ))
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact (hn rfl).elim
    | succ m => simpa only [Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_succ,Int.cast_add,Int.cast_one] using pos m
  | negSucc m =>
    simpa only [Int.cast_negSucc,Nat.cast_succ,mul_neg] using reflect _ (pos m)

end UV.ThermalPair
