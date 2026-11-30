import UV.ThermalPairWeakDynamics
import UV.ThermalPairWeakStanding
import UV.ThermalPairWeakDyson

/-! Photon and current weights of the self-adjoint occupational
Hamiltonian. The common invariant eigenvector domain is replaced by
weak identities on the exact kinetic graph. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace

/-- Cosine coefficient of the connected Gibbs two-point function at the
signed bosonic frequency. The constant may be any static subtraction. -/
def connectedThermalCoefficient {ι : Type*} (β Z : ℝ) (E : ι → ℝ) (entries : ι → ι → ℂ)
    (disconnected : ℝ) (n : ℤ) :=
  ∫ τ in (0:ℝ)..β, (heatTwoPoint β Z E entries τ-disconnected)*cos ((2*π/β)*(n:ℝ)*τ)

/-- The oscillator equations on realized graph coordinates. The
selected current is Hermitian, as for a real standing wave. -/
theorem actual_standing_equations {d m a r : ℝ} (hd : 0<d) (ha : 0<a) (ha1 : 1≤a)
    (hr : 0<r) (g : ℝ) (J : MaxwellMode → EndOp) {M : ℝ} (hM : 0≤M)
    (hj : ∀ j,‖J j‖≤M) (fib : ∀ j,Fiber (J j) ∧ Fiber (star (J j)))
    (i : MaxwellMode) (realJ : IsSelfAdjoint (J i)) (x y : MatterOccupation) :
    let V := freeResolventToPhotonDomain d m ha
    let W := operator hd hr g J hM hj
    let K := fun u : MatterOccupation => u-(a:ℂ) • physicalFreeResolvent d m ha u + W (V u)
    let X := formPosition hd i
    let P := formMomentum hd i
    let k := photonFrequency d i
    ⟪K x,X (V y)⟫-⟪X (V x),K y⟫ = -Complex.I*⟪(V x).val,P (V y)⟫ ∧
    ⟪K x,P (V y)⟫-⟪P (V x),K y⟫ =
      Complex.I*((k:ℂ)^2*⟪(V x).val,X (V y)⟫+((g*k*exp (-r*k):ℝ):ℂ)*⟪(V x).val,J i (V y).val⟫) := by
  intro V W K X P k
  have adj : (J i).adjoint=J i := realJ.star_eq
  let F := fun u : MatterOccupation => u-(a:ℂ) • physicalFreeResolvent d m ha u
  obtain ⟨wa,wc⟩ := graph_interaction_ladders (m := m) hd ha ha1 hr g J hM hj fib i x y
  rw [adj] at wc
  have fa := free_annihilation_commutator hd m i (V x) (V y) (F x) (F y)
    (physical_free_component ha x) (physical_free_component ha y)
  have fc := free_creation_commutator hd m i (V x) (V y) (F x) (F y)
    (physical_free_component ha x) (physical_free_component ha y)
  apply standing_weak_equations hd i r g (J i) (V x) (V y) (K x) (K y)
  · simp only [K,inner_add_left,inner_add_right]
    linear_combination fa + wa
  · simp only [K,inner_add_left,inner_add_right]
    linear_combination fc + wc

/-- The implemented weak dynamics provides the measure identity and soft
weight for a selected Hermitian current on a complete Gibbs eigenbasis
of the actual all-mode Hamiltonian. -/
theorem realized_photon_weight {ι : Type*} [Nonempty ι] {d m a r β : ℝ}
    (hd : 0<d) (ha : 0<a) (ha1 : 1≤a) (hr : 0<r) (hβ : 0<β) (g : ℝ)
    (J : MaxwellMode → EndOp) {M : ℝ} (hM : 0≤M)
    (hj : ∀ j,‖J j‖≤M) (fib : ∀ j,Fiber (J j) ∧ Fiber (star (J j)))
    (i : MaxwellMode) (realJ : IsSelfAdjoint (J i))
    (b : HilbertBasis ι ℂ MatterOccupation) (E : ι → ℝ)
    (u : ι → MatterOccupation) (bu : ∀ j,physicalFreeResolvent d m ha (u j)=b j)
    (eigen : ∀ j,u j-(a:ℂ) • physicalFreeResolvent d m ha (u j) +
      operator hd hr g J hM hj (freeResolventToPhotonDomain d m ha (u j))=(E j:ℂ) • b j)
    (cost : ℝ) (lower : ∀ j,(∑' z,physicalFreeEnergy d m z*‖b j z‖^2)/2-cost≤E j)
    (half : Summable fun j => exp (-(β/2)*E j)) :
    let A := fun j => formPosition hd i (freeResolventToPhotonDomain d m ha (u j))
    let k := photonFrequency d i
    let c := g*k*exp (-r*k)
    let Z := ∑' j,exp (-β*E j)
    let ρ := gibbsSpectrum β Z E (fun j l => ⟪b j,A l⟫)
    let η := gibbsSpectrum β Z E (fun j l => ⟪b j,J i (b l)⟫)
    (ρ.withDensity (fun s => ENNReal.ofReal ((s-k^2)^2)) = ENNReal.ofReal (c^2) • η) ∧
    ρ univ=1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ)=k^2 ∧
      (∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2))) ∧
    ∀ (n : ℤ), n≠0 → ∀ dA dJ : ℝ,
      let C₀ := (((2*π/β)*(n:ℝ))^2+k^2)⁻¹
      connectedThermalCoefficient β Z E (fun j l => ⟪b j,A l⟫) dA n =
        C₀+c^2*C₀^2*connectedThermalCoefficient β Z E
          (fun j l => ⟪b j,J i (b l)⟫) dJ n := by
  intro A k c Z ρ η
  let V := freeResolventToPhotonDomain d m ha
  let P := fun j => formMomentum hd i (V (u j))
  let T := fun j => J i (b j)
  have v (j) : (V (u j)).val=b j := bu j
  have norm (j) : ‖b j‖=1 := b.orthonormal.norm_eq_one j
  have symmetric (j l) : ⟪A j,b l⟫=⟪b j,A l⟫ ∧ ⟪P j,b l⟫=⟪b j,P l⟫ := by
    have h := form_quadratures_symmetric hd i (V (u j)) (V (u l))
    rw [v,v] at h
    exact h
  have herm (j l) : ‖⟪b l,A j⟫‖=‖⟪b j,A l⟫‖ :=
    (norm_inner_symm _ _).trans (congrArg (fun z : ℂ => ‖z‖) (symmetric j l).1)
  have row (j l) := actual_standing_equations (m := m) hd ha ha1 hr g J hM hj fib i realJ (u j) (u l)
  have hv (j l) : ((E j-E l:ℝ):ℂ)*⟪b j,A l⟫=-Complex.I*⟪b j,P l⟫ := by
    have h := (row j l).1
    dsimp only at h
    rw [eigen,eigen,v,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
    change (E j:ℂ)*⟪b j,A l⟫-(E l:ℂ)*⟪A j,b l⟫ = -Complex.I*⟪b j,P l⟫ at h
    rw [(symmetric j l).1] at h
    simpa only [Complex.ofReal_sub,sub_mul] using h
  have hp (j l) : ((E j-E l:ℝ):ℂ)*⟪b j,P l⟫=Complex.I*((k^2:ℝ)*⟪b j,A l⟫+c*⟪b j,T l⟫) := by
    have h := (row j l).2
    dsimp only at h
    rw [eigen,eigen,v,v,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
    change (E j:ℂ)*⟪b j,P l⟫-(E l:ℂ)*⟪P j,b l⟫ =
      Complex.I*((k:ℂ)^2*⟪b j,A l⟫+(c:ℂ)*⟪b j,T l⟫) at h
    rw [(symmetric j l).2] at h
    simpa only [Complex.ofReal_sub,sub_mul,Complex.ofReal_pow] using h
  have ccr (j) : ⟪A j,P j⟫-⟪P j,A j⟫=Complex.I := by
    have h := form_weak_ccr hd i (V (u j))
    rw [v,norm,one_pow] at h
    simpa [A,P,V] using h
  have comm (j) : ⟪P j,T j⟫=⟪T j,P j⟫ := by
    have h := form_momentum_current hd i (fib i).1
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp realJ) (V (u j)) (V (u j))
    simpa only [P,T,v] using h
  have cur (j) : ‖T j‖≤M := by
    apply ((J i).le_opNorm (b j)).trans
    rw [norm,mul_one]
    exact hj i
  have form (j) : (1/4:ℝ)*(k^2*‖A j‖^2+‖P j‖^2)≤E j+(cost+k/4) := by
    have h := form_quadrature_energy_le hd i (V (u j))
    rw [v,norm,one_pow,mul_one] at h
    have s := (shifted_diagonal_unshifted_form (physicalFreeEnergy d m) (physical_nonnegative d m) ha (u j)).1
    rw [bu] at s
    have si : Summable (fun z => photonEnergy d z*‖b j z‖^2) := v j ▸ (V (u j)).property
    have en := si.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_right (photon_le_physical d m z) (sq_nonneg _)) s
    change k^2*‖A j‖^2+‖P j‖^2≤_ at h
    linarith only [h,en,lower j]
  have sum₁ := photon_weight_from_weak_energy b E A P T hβ (photonFrequency_pos hd i).ne'
    (by norm_num : (0:ℝ)<1/4) c herm hv hp ccr comm cur form half
  have summable := (shifted_gibbs_moment hβ E
    (fun j => (mul_nonneg (by norm_num : (0:ℝ)≤1/4)
      (add_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg ‖A j‖)) (sq_nonneg ‖P j‖))).trans (form j)) half).1
  have hZ : 0<Z := summable.tsum_pos (fun _ => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _)
  refine ⟨weak_transition_measure hβ hZ E (fun j l => ⟪b j,A l⟫)
    (fun j l => ⟪b j,P l⟫) (fun j l => ⟪b j,T l⟫) k c hv hp,sum₁.1,sum₁.2.1,sum₁.2.2.1,sum₁.2.2.2,?_⟩
  intro n hn dA dJ
  exact (weak_matsubara_dyson b E A P T hβ (photonFrequency_pos hd i).ne'
    (by norm_num : (0:ℝ)<1/4) c herm hv hp ccr comm cur form half dA dJ n hn).1

end UV.ThermalPair.Smeared.Interaction
