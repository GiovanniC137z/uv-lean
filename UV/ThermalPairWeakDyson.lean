import UV.ThermalPairWeakSpectrum
import UV.ThermalPairLehmann

/-! The thermal-circle Dyson identity from weak oscillator equations on the
energy basis. Only first applications to the energy eigenvectors occur. -/

noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace

variable {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem weak_heat_rows (b : HilbertBasis ι ℂ K) (X : ι → K) (p : ι → ℝ)
    (hp : ∀ i,0≤p i) (sx : Summable (fun i => p i*‖X i‖^2))
    (herm : ∀ i j, ‖⟪b j,X i⟫‖ = ‖⟪b i,X j⟫‖) :
    Summable (fun z : ι×ι => p z.1*‖⟪b z.1,X z.2⟫‖^2) := by
  have row (i : ι) : HasSum (fun j => p i*‖⟪b i,X j⟫‖^2) (p i*‖X i‖^2) := by
    apply ((core_parseval_squares (LinearIsometry.id : K →ₗᵢ[ℂ] K) b b (by simp) (X i)).mul_left (p i)).congr_fun
    intro j; rw [herm i j]
  have nonneg (z : ι×ι) : 0≤p z.1*‖⟪b z.1,X z.2⟫‖^2 := mul_nonneg (hp _) (sq_nonneg _)
  apply (summable_prod_of_nonneg nonneg).mpr
  refine ⟨fun i => (row i).summable,?_⟩
  change Summable (fun i => ∑' j, p i*‖⟪b i,X j⟫‖^2)
  exact sx.congr (fun i => (row i).tsum_eq.symm)

/-- Away from uncoupling, the weak transition identity and the photon
matrix symmetry force the current matrix norm symmetry, also for
degenerate pairs and at resonant squared gaps. -/
theorem weak_current_norm_symmetry {k c : ℝ} (hc : c≠0)
    (E : ι → ℝ) (A P J : ι → ι → ℂ) (herm : ∀ i j, ‖A j i‖=‖A i j‖)
    (velocity : ∀ i j, ((E i-E j:ℝ):ℂ)*A i j=(-Complex.I)*P i j)
    (force : ∀ i j, ((E i-E j:ℝ):ℂ)*P i j=Complex.I*((k^2:ℝ)*A i j+c*J i j)) :
    ∀ i j, ‖J j i‖=‖J i j‖ := by
  intro i j
  have h (u v : ι) := congrArg (fun z : ℂ => ‖z‖)
    (weak_transition_entry E A P J k c velocity force u v)
  have z := h i j
  have w := h j i
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at z w
  rw [show (E i-E j)^2=(E j-E i)^2 by ring,herm i j] at w
  exact mul_left_cancel₀ (abs_ne_zero.mpr hc) (w.symm.trans z)

/-- Connected thermal Fourier coefficients at any signed nonzero
Matsubara index. Frequency reversal fixes the resolvent and the cosine
coefficient, while the sine coefficient vanishes. -/
theorem connected_lehmann_transform_int [Countable ι] {β Z : ℝ} (hβ : 0<β) (hZ : 0<Z)
    (E : ι → ℝ) (A : ι → ι → ℂ) (sym : ∀ i j, ‖A j i‖=‖A i j‖)
    (sums : Summable fun z : ι × ι => exp (-β*E z.1)/Z*‖A z.1 z.2‖^2)
    (disconnected : ℝ) (n : ℤ) (hn : n≠0) :
    let ν := (2*π/β)*(n:ℝ)
    let C := fun t => heatTwoPoint β Z E A t - disconnected
    (∫ t in (0:ℝ)..β, C t*cos (ν*t)) = energyResolvent (gibbsSpectrum β Z E A) (ν^2) ∧
      (∫ t in (0:ℝ)..β, C t*sin (ν*t))=0 := by
  let C := fun t => heatTwoPoint β Z E A t - disconnected
  let mode := fun ν : ℝ => (∫ t in (0:ℝ)..β, C t*cos (ν*t)) = energyResolvent (gibbsSpectrum β Z E A) (ν^2) ∧
    (∫ t in (0:ℝ)..β, C t*sin (ν*t))=0
  have pos (m : ℕ) : mode ((2*π/β)*((m:ℝ)+1)) :=
    connected_lehmann_transform hβ hZ E A sym sums disconnected m
  have reflect (ν : ℝ) (h : mode ν) : mode (-ν) := by
    simpa only [mode,neg_sq,neg_mul,cos_neg,sin_neg,mul_neg,intervalIntegral.integral_neg,neg_eq_zero] using h
  change mode ((2*π/β)*(n:ℝ))
  cases n with
  | ofNat m =>
    cases m with
    | zero => exact (hn rfl).elim
    | succ m => simpa only [Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_succ,Int.cast_add,Int.cast_one] using pos m
  | negSucc m => simpa only [Int.cast_negSucc,Nat.cast_succ,mul_neg] using reflect _ (pos m)

/-- Weak energy-basis Dyson covariance at all signed nonzero Matsubara
indices. Photon and current use the same interacting energies. The photon
identity holds at zero coupling without a current input. Current row
summability and its vanishing sine coefficient are unconditional when
coupled, and also hold at zero coupling for a Hermitian current. -/
theorem weak_matsubara_dyson [Nonempty ι] (b : HilbertBasis ι ℂ K) (E : ι → ℝ)
    (X P J : ι → K) {β k a B C : ℝ} (hβ : 0<β) (hk : k≠0) (ha : 0<a) (c : ℝ)
    (herm : ∀ i j, ‖⟪b j,X i⟫‖=‖⟪b i,X j⟫‖)
    (velocity : ∀ i j, ((E i-E j:ℝ):ℂ)*⟪b i,X j⟫=(-Complex.I)*⟪b i,P j⟫)
    (force : ∀ i j, ((E i-E j:ℝ):ℂ)*⟪b i,P j⟫=Complex.I*((k^2:ℝ)*⟪b i,X j⟫+c*⟪b i,J j⟫))
    (ccr : ∀ i, ⟪X i,P i⟫-⟪P i,X i⟫=Complex.I) (commute : ∀ i, ⟪P i,J i⟫=⟪J i,P i⟫)
    (current : ∀ i, ‖J i‖≤B) (form : ∀ i, a*(k^2*‖X i‖^2+‖P i‖^2)≤E i+C)
    (half : Summable (fun i => exp (-(β/2)*E i))) (dX dJ : ℝ) (n : ℤ) (hn : n≠0) :
    let Z := ∑' i, exp (-β*E i)
    let ν := (2*π/β)*(n:ℝ)
    let C₀ := (ν^2+k^2)⁻¹
    let x := fun t => heatTwoPoint β Z E (fun i j => ⟪b i,X j⟫) t-dX
    let j := fun t => heatTwoPoint β Z E (fun i l => ⟪b i,J l⟫) t-dJ
    (∫ t in (0:ℝ)..β, x t*cos (ν*t))=C₀+c^2*C₀^2*(∫ t in (0:ℝ)..β, j t*cos (ν*t)) ∧
    (∫ t in (0:ℝ)..β, x t*sin (ν*t))=0 ∧
    ((c≠0 ∨ ∀ i l, ‖⟪b l,J i⟫‖=‖⟪b i,J l⟫‖) →
      Summable (fun z : ι×ι => exp (-β*E z.1)/Z*‖⟪b z.1,J z.2⟫‖^2) ∧
      (∫ t in (0:ℝ)..β, j t*cos (ν*t))=energyResolvent (gibbsSpectrum β Z E (fun i l => ⟪b i,J l⟫)) (ν^2) ∧
      (∫ t in (0:ℝ)..β, j t*sin (ν*t))=0) := by
  classical
  intro Z ν C₀ x j
  letI : Countable ι := countable_univ_iff.mp (half.countable_support.mono (fun i _ => (exp_pos _).ne'))
  have lo (i) : 0≤E i+C :=
    (mul_nonneg ha.le (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))).trans (form i)
  obtain ⟨s0,s1⟩ := shifted_gibbs_moment hβ E lo half
  have hZ : 0<Z := s0.tsum_pos (fun i => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _)
  let p := fun i => exp (-β*E i)/Z
  have p0 (i : ι) : 0≤p i := (div_pos (exp_pos _) hZ).le
  have sp : Summable p := s0.div_const _
  have sE : Summable (fun i => p i*(E i+C)) := by
    apply (s1.div_const Z).congr
    intro i; dsimp [p]; ring
  have sx : Summable (fun i => p i*‖X i‖^2) := by
    apply (sE.mul_left ((a*k^2)⁻¹)).of_nonneg_of_le (fun i => mul_nonneg (p0 i) (sq_nonneg _))
    intro i
    have bx : ‖X i‖^2 ≤ (a*k^2)⁻¹*(E i+C) := by
      rw [←div_eq_inv_mul,le_div_iff₀ (mul_pos ha (sq_pos_of_ne_zero hk))]
      nlinarith only [form i,mul_nonneg ha.le (sq_nonneg ‖P i‖)]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left bx (p0 i)
  have sj : Summable (fun i => p i*‖J i‖^2) := by
    apply (sp.mul_right (B^2)).of_nonneg_of_le (fun i => mul_nonneg (p0 i) (sq_nonneg _))
    intro i
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (current i) 2) (p0 i)
  let ρ := gibbsSpectrum β Z E (fun i j => ⟪b i,X j⟫)
  let η := gibbsSpectrum β Z E (fun i j => ⟪b i,J j⟫)
  have ⟨mass,first,mean,_⟩ := photon_weight_from_weak_energy b E X P J hβ hk ha c herm velocity force ccr commute current form half
  letI : IsProbabilityMeasure ρ := ⟨mass⟩
  have nv : ν≠0 := mul_ne_zero (by dsimp; positivity : (2*π/β)≠0) (Int.cast_ne_zero.mpr hn)
  have eq := weak_transition_measure hβ hZ E _ _ _ k c velocity force
  have dyson := (dyson_from_energy_measures (ρ := ρ) (η := η) (sq_pos_of_ne_zero nv)
    ((gibbs_positive_energy _ _ _ _).mono fun _ => le_of_lt) first mean eq).2.2.2
  have ax := connected_lehmann_transform_int hβ hZ E _ herm (weak_heat_rows b X p p0 sx herm) dX n hn
  have ac : (∫ t in (0:ℝ)..β, x t*cos (ν*t))=energyResolvent ρ (ν^2) := ax.1
  have jconn (cond : c≠0 ∨ ∀ i l, ‖⟪b l,J i⟫‖=‖⟪b i,J l⟫‖) :
      Summable (fun z : ι×ι => p z.1*‖⟪b z.1,J z.2⟫‖^2) ∧
      (∫ t in (0:ℝ)..β, j t*cos (ν*t))=energyResolvent η (ν^2) ∧
      (∫ t in (0:ℝ)..β, j t*sin (ν*t))=0 := by
    have sym := cond.elim (fun hc => weak_current_norm_symmetry hc E _ _ _ herm velocity force) id
    have rows := weak_heat_rows b J p p0 sj sym
    exact ⟨rows,connected_lehmann_transform_int hβ hZ E _ sym rows dJ n hn⟩
  refine ⟨?_,ax.2,jconn⟩
  rw [ac,dyson]
  by_cases hc : c=0
  · simp [hc,C₀]
  · rw [(jconn (Or.inl hc)).2.1]

end UV.ThermalPair
