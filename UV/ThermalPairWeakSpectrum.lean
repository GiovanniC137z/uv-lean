import UV.ThermalPairDysonMeasure

/-! Weak oscillator contacts on eigenstates. Only the first applications
of the coordinate, momentum and current to each basis vector are used. -/
noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace ENNReal

variable {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The two weak Heisenberg equations imply the squared-gap identity even
at zero gaps, without applying an unbounded operator a second time. -/
theorem weak_transition_entry (E : ι → ℝ) (A P J : ι → ι → ℂ) (k c : ℝ)
    (velocity : ∀ i j, ((E i-E j:ℝ):ℂ)*A i j=(-Complex.I)*P i j)
    (force : ∀ i j, ((E i-E j:ℝ):ℂ)*P i j=Complex.I*((k^2:ℝ)*A i j+c*J i j))
    (i j : ι) :
    (((E j-E i)^2-k^2:ℝ):ℂ)*A i j=(c:ℂ)*J i j := by
  have z := velocity i j
  have w := force i j
  push_cast at z w ⊢
  linear_combination ((E i:ℂ)-(E j:ℂ))*z - Complex.I*w -
    (((k:ℂ)^2)*A i j+(c:ℂ)*J i j)*Complex.I_sq

theorem weak_transition_measure {β Z : ℝ} (hb : 0<β) (hz : 0<Z)
    (E : ι → ℝ) (A P J : ι → ι → ℂ) (k c : ℝ)
    (velocity : ∀ i j, ((E i-E j:ℝ):ℂ)*A i j=(-Complex.I)*P i j)
    (force : ∀ i j, ((E i-E j:ℝ):ℂ)*P i j=Complex.I*((k^2:ℝ)*A i j+c*J i j)) :
    (gibbsSpectrum β Z E A).withDensity (fun s => ENNReal.ofReal ((s-k^2)^2)) =
      ENNReal.ofReal (c^2) • gibbsSpectrum β Z E J :=
  transition_measure_identity hb hz E k c A J (fun ij =>
    weak_transition_entry E A P J k c velocity force ij.val.1 ij.val.2)

private theorem weak_parseval_contact (b : HilbertBasis ι ℂ K) (E : ι → ℝ) (i : ι) (x y : K)
    (matrix : ∀ j, ⟪b j,y⟫=((E j-E i:ℝ):ℂ)*⟪b j,x⟫) :
    HasSum (fun j => 2*(E j-E i)*‖⟪b j,x⟫‖^2) (2*⟪x,y⟫.re) := by
  apply ((Complex.hasSum_re (b.hasSum_inner_mul_inner x y)).mul_left 2).congr_fun
  intro j
  rw [matrix j]
  have eq : ⟪x,b j⟫ * ⟪b j,x⟫ = (‖⟪b j,x⟫‖^2:ℝ) := by
    rw [show ⟪x,b j⟫ = (starRingEnd ℂ) ⟪b j,x⟫ from (inner_conj_symm (𝕜:=ℂ) _ _).symm,
      ←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
  change _=2*(⟪x,b j⟫*(((E j-E i:ℝ):ℂ)*⟪b j,x⟫)).re
  rw [mul_left_comm ⟪x,b j⟫,eq,Complex.re_ofReal_mul,Complex.ofReal_re,mul_assoc]

private theorem weak_contact_values (x p j : K) (k c : ℝ)
    (ccr : ⟪x,p⟫-⟪p,x⟫=Complex.I) (commute : ⟪p,j⟫=⟪j,p⟫) :
    2*⟪x,(-Complex.I) • p⟫.re=1 ∧
      2*⟪p,Complex.I • (((k^2:ℝ):ℂ) • x+(c:ℂ) • j)⟫.re=k^2 := by
  have ccr' := congrArg Complex.im ccr
  have cj := congrArg Complex.im commute
  have px : ⟪p,x⟫=(starRingEnd ℂ) ⟪x,p⟫ := (inner_conj_symm (𝕜:=ℂ) _ _).symm
  have jp : ⟪j,p⟫=(starRingEnd ℂ) ⟪p,j⟫ := (inner_conj_symm (𝕜:=ℂ) _ _).symm
  simp only [Complex.sub_im,px,jp,Complex.conj_im,Complex.I_im] at ccr' cj
  simp only [inner_smul_right,inner_add_right,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,
    Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,px,
    Complex.conj_re,Complex.conj_im]
  constructor
  · linarith only [ccr']
  · nlinarith only [congrArg (fun v : ℝ => k^2*v) ccr',congrArg (fun v : ℝ => c*v) cj]

/-- The two real contact row sums, from the weak CCR and commuting
current-momentum forms on each actual eigenstate. Vectors may have
infinite occupation support. -/
theorem weak_contact_row_sums (b : HilbertBasis ι ℂ K) (E : ι → ℝ) (X P J : ι → K) (k c : ℝ)
    (velocity : ∀ i j, ((E i-E j:ℝ):ℂ)*⟪b i,X j⟫=(-Complex.I)*⟪b i,P j⟫)
    (force : ∀ i j, ((E i-E j:ℝ):ℂ)*⟪b i,P j⟫=Complex.I*((k^2:ℝ)*⟪b i,X j⟫+c*⟪b i,J j⟫))
    (ccr : ∀ i, ⟪X i,P i⟫-⟪P i,X i⟫=Complex.I)
    (commute : ∀ i, ⟪P i,J i⟫=⟪J i,P i⟫) (i : ι) :
    HasSum (fun j => 2*(E j-E i)*‖⟪b j,X i⟫‖^2) 1 ∧
    HasSum (fun j => 2*(E j-E i)^3*‖⟪b j,X i⟫‖^2) (k^2) := by
  obtain ⟨xval,pval⟩ := weak_contact_values (X i) (P i) (J i) k c (ccr i) (commute i)
  constructor
  · rw [←xval]
    apply weak_parseval_contact
    intro j; rw [inner_smul_right,velocity]
  · rw [←pval]
    have h := weak_parseval_contact b E i (P i) (Complex.I • (((k^2:ℝ):ℂ) • X i+(c:ℂ) • J i))
      (fun j => by simp only [inner_smul_right,inner_add_right,force])
    apply h.congr_fun
    intro j
    have eq := congrArg (fun z : ℂ => ‖z‖^2) (velocity j i)
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs] at eq
    rw [←eq]
    ring


/-- Young's inequality and Parseval give absolute summability on all ordered
Gibbs pairs. The required thermal norms involve only first applications. -/
theorem weak_gibbs_contact_summable (b : HilbertBasis ι ℂ K) (E : ι → ℝ) (X Y : ι → K)
    (p : ι → ℝ) (hp : ∀ i, 0≤p i)
    (sx : Summable (fun i => p i*‖X i‖^2)) (sy : Summable (fun i => p i*‖Y i‖^2))
    (entry : ∀ i j, ⟪b j,Y i⟫=((E j-E i:ℝ):ℂ)*⟪b j,X i⟫) :
    Summable (fun z : ι×ι => p z.1*(2*(E z.2-E z.1)*‖⟪b z.2,X z.1⟫‖^2)) := by
  let A := fun (z : ι×ι) => p z.1*(‖⟪b z.2,X z.1⟫‖^2+‖⟪b z.2,Y z.1⟫‖^2)
  have parseval (v : K) : HasSum (fun j => ‖⟪b j,v⟫‖^2) (‖v‖^2) :=
    core_parseval_squares (LinearIsometry.id : K →ₗᵢ[ℂ] K) b b (by simp) v
  have row (i : ι) : HasSum (fun j => A (i,j)) (p i*(‖X i‖^2+‖Y i‖^2)) :=
    ((parseval (X i)).add (parseval (Y i))).mul_left _
  have summ : Summable A := (summable_prod_of_nonneg (fun z => mul_nonneg (hp z.1)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))).mpr ⟨fun i => (row i).summable,by
      change Summable (fun i => ∑' j, A (i,j)); simp_rw [(row _).tsum_eq,mul_add]; exact sx.add sy⟩
  apply Summable.of_norm
  apply summ.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨i,j⟩
  have en := congrArg (fun z : ℂ => ‖z‖) (entry i j)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at en
  change ‖p i*(2*(E j-E i)*‖⟪b j,X i⟫‖^2)‖≤_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i),abs_mul,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (sq_nonneg ‖⟪b j,X i⟫‖)]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  change 2 * |E j-E i| * ‖⟪b j,X i⟫‖^2 ≤ ‖⟪b j,X i⟫‖^2+‖⟪b j,Y i⟫‖^2
  calc
    _ = 2*‖⟪b j,Y i⟫‖*‖⟪b j,X i⟫‖ := by rw [en]; ring
    _ ≤ _ := by nlinarith [sq_nonneg (‖⟪b j,Y i⟫‖-‖⟪b j,X i⟫‖)]

/-- The full Gibbs contact identities in squared transition energy from
weak oscillator matrix elements on the energy eigenvectors. No common
invariant eigenvector domain is required for operator products. -/
theorem photon_weight_from_weak_forms (b : HilbertBasis ι ℂ K) (E : ι → ℝ) (X P J : ι → K)
    {β Z k : ℝ} (hβ : 0<β) (hZ : 0<Z) (hk : k≠0) (c : ℝ)
    (partition : HasSum (fun i => exp (-β*E i)) Z)
    (herm : ∀ i j, ‖⟪b j,X i⟫‖=‖⟪b i,X j⟫‖)
    (velocity : ∀ i j, ((E i-E j:ℝ):ℂ)*⟪b i,X j⟫=(-Complex.I)*⟪b i,P j⟫)
    (force : ∀ i j, ((E i-E j:ℝ):ℂ)*⟪b i,P j⟫=Complex.I*((k^2:ℝ)*⟪b i,X j⟫+c*⟪b i,J j⟫))
    (ccr : ∀ i, ⟪X i,P i⟫-⟪P i,X i⟫=Complex.I) (commute : ∀ i, ⟪P i,J i⟫=⟪J i,P i⟫)
    (sx : Summable fun i => exp (-β*E i)/Z*‖X i‖^2)
    (sp : Summable fun i => exp (-β*E i)/Z*‖P i‖^2)
    (sf : Summable fun i => exp (-β*E i)/Z*‖((k^2:ℝ):ℂ) • X i + (c:ℂ) • J i‖^2) :
    let ρ := gibbsSpectrum β Z E (fun i j => ⟪b i,X j⟫)
    ρ univ=1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ)=k^2 ∧
      ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2)) := by
  intro ρ
  let p := fun i => exp (-β*E i)/Z
  let a := fun i j => ⟪b i,X j⟫
  let F := fun i => ((k^2:ℝ):ℂ) • X i+(c:ℂ) • J i
  have pos (i) : 0≤p i := (div_pos (exp_pos _) hZ).le
  have s0 := weak_gibbs_contact_summable b E X (fun i => (-Complex.I) • P i) p pos sx
    (by simpa only [p,norm_smul,norm_neg,Complex.norm_I,one_mul] using sp) (fun i j => by rw [inner_smul_right,velocity])
  have s1 := weak_gibbs_contact_summable b E P (fun i => Complex.I • F i) p pos sp
    (by simpa only [p,F,norm_smul,Complex.norm_I,one_mul] using sf) (fun i j => by simp only [F,inner_smul_right,inner_add_right,force])
  have coeff (i j) : ‖⟪b j,P i⟫‖^2 = (E j-E i)^2*‖a i j‖^2 := by
    have z := congrArg (fun z : ℂ => ‖z‖^2) (velocity j i)
    simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at z
    rw [←z,herm i j]
  have g0 : Summable (contactEntry β Z E a 0) := s0.congr (fun ⟨i,j⟩ => by simp [contactEntry,p,a,herm i j])
  have g1 : Summable (contactEntry β Z E a 1) := s1.congr (fun ⟨i,j⟩ => by
    dsimp [contactEntry,p]; rw [coeff]; ring)
  have rows := weak_contact_row_sums b E X P J k c velocity force ccr commute
  have weight : HasSum p 1 := by simpa [p,div_self hZ.ne'] using partition.div_const Z
  have n0 (i : ι) : (∑' j, contactEntry β Z E a 0 (i,j))=p i := by
    have r := ((rows i).1.mul_left (p i)).tsum_eq
    rw [mul_one] at r
    refine (tsum_congr (fun j => ?_)).trans r
    simp [contactEntry,p,a,herm i j]
  have n1 (i : ι) : (∑' j, contactEntry β Z E a 1 (i,j))=p i*k^2 := by
    refine (tsum_congr (fun j => ?_)).trans (((rows i).2.mul_left (p i)).tsum_eq)
    dsimp [contactEntry,p,a]; rw [herm i j]; ring
  obtain ⟨mass,first⟩ := gibbs_contact_sum_rules hβ hZ E a herm g0 g1
    (g0.tsum_prod.trans ((tsum_congr n0).trans weight.tsum_eq))
    (g1.tsum_prod.trans ((tsum_congr n1).trans (by simpa using (weight.mul_right (k^2)).tsum_eq)))
  have support := gibbs_positive_energy β Z E a
  have nonneg := support.mono fun _ hs => hs.le
  have integ : Integrable (fun s : ℝ => s) ρ := ⟨measurable_id.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal nonneg).mpr (first.trans_lt ENNReal.ofReal_lt_top)⟩
  have mean : (∫ s, s ∂ρ)=k^2 := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae nonneg) (sq_nonneg k)).mp
    ((ofReal_integral_eq_lintegral_ofReal integ nonneg).trans first)
  exact ⟨mass,integ,mean,low_energy_fraction ρ hk mass support integ mean⟩



/-- The weak spectral proof with physical thermal bounds. The partition is
computed from the given energies, and the range of the canonical vectors
need not lie in the domain of the Hamiltonian. -/
theorem photon_weight_from_weak_energy [Nonempty ι] (b : HilbertBasis ι ℂ K) (E : ι → ℝ)
    (X P J : ι → K) {β k a B C : ℝ} (hβ : 0<β) (hk : k≠0) (ha : 0<a) (c : ℝ)
    (herm : ∀ i j, ‖⟪b j,X i⟫‖=‖⟪b i,X j⟫‖)
    (velocity : ∀ i j, ((E i-E j:ℝ):ℂ)*⟪b i,X j⟫=(-Complex.I)*⟪b i,P j⟫)
    (force : ∀ i j, ((E i-E j:ℝ):ℂ)*⟪b i,P j⟫=Complex.I*((k^2:ℝ)*⟪b i,X j⟫+c*⟪b i,J j⟫))
    (ccr : ∀ i, ⟪X i,P i⟫-⟪P i,X i⟫=Complex.I) (commute : ∀ i, ⟪P i,J i⟫=⟪J i,P i⟫)
    (current : ∀ i, ‖J i‖≤B) (form : ∀ i, a*(k^2*‖X i‖^2+‖P i‖^2)≤E i+C)
    (half : Summable (fun i => exp (-(β/2)*E i))) :
    let Z := ∑' i, exp (-β*E i)
    let ρ := gibbsSpectrum β Z E (fun i j => ⟪b i,X j⟫)
    ρ univ=1 ∧ Integrable (fun s : ℝ => s) ρ ∧ (∫ s, s ∂ρ)=k^2 ∧
      ∀ Λ : ℝ, 1<Λ → 1-(Λ^2)⁻¹ ≤ ρ.real (Ioc 0 (Λ^2*k^2)) := by
  intro Z
  have lo (i : ι) : 0≤E i+C := (mul_nonneg ha.le (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))).trans (form i)
  obtain ⟨s0,s1⟩ := shifted_gibbs_moment hβ E lo half
  have hZ : 0<Z := s0.tsum_pos (fun i => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _)
  let p := fun i => exp (-β*E i)/Z
  have p0 (i : ι) : 0≤p i := (div_pos (exp_pos _) hZ).le
  have sp : Summable p := s0.div_const _
  have sE : Summable (fun i => p i*(E i+C)) := by
    apply (s1.div_const Z).congr
    intro i; dsimp [p]; ring
  have x (i : ι) : ‖X i‖^2 ≤ (a*k^2)⁻¹*(E i+C) := by
    rw [←div_eq_inv_mul,le_div_iff₀ (mul_pos ha (sq_pos_of_ne_zero hk))]
    nlinarith only [form i,mul_nonneg ha.le (sq_nonneg ‖P i‖)]
  have v (i : ι) : ‖P i‖^2 ≤ a⁻¹*(E i+C) := by
    rw [←div_eq_inv_mul,le_div_iff₀ ha]
    nlinarith only [form i,mul_nonneg ha.le (mul_nonneg (sq_nonneg k) (sq_nonneg ‖X i‖))]
  have sx : Summable (fun i => p i*‖X i‖^2) := by
    apply (sE.mul_left ((a*k^2)⁻¹)).of_nonneg_of_le (fun i => mul_nonneg (p0 i) (sq_nonneg _))
    intro i
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (x i) (p0 i)
  have sv : Summable (fun i => p i*‖P i‖^2) := by
    apply (sE.mul_left a⁻¹).of_nonneg_of_le (fun i => mul_nonneg (p0 i) (sq_nonneg _))
    intro i
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (v i) (p0 i)
  have forceBound (i : ι) : ‖((k^2:ℝ):ℂ) • X i + (c:ℂ) • J i‖^2 ≤
      2*k^4*‖X i‖^2 + 2*c^2*B^2 := by
    have h := norm_add_le (((k^2:ℝ):ℂ) • X i) ((c:ℂ) • J i)
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg k)] at h
    have t := h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (current i) (abs_nonneg _)) _)
    have bound := pow_le_pow_left₀ (norm_nonneg _) t 2
    nlinarith only [bound,sq_nonneg (k^2*‖X i‖- |c| * B),
      show (|c| * B)^2=c^2*B^2 by rw [mul_pow,sq_abs]]
  apply photon_weight_from_weak_forms b E X P J hβ hZ hk c s0.hasSum herm velocity force ccr commute sx sv
  apply ((sx.mul_left (2*k^4)).add (sp.mul_right (2*c^2*B^2))).of_nonneg_of_le
    (fun i => mul_nonneg (p0 i) (sq_nonneg _))
  intro i
  simpa only [mul_add,mul_left_comm] using mul_le_mul_of_nonneg_left (forceBound i) (p0 i)

end UV.ThermalPair
