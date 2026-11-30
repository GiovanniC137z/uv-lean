import UV.ThermalPairOscillator
import UV.ThermalPairHamiltonian

/-! The common finite-occupation domain of the transverse standing mode
with arbitrary spectator space, using the actual occupation Hilbert norm. -/
noncomputable section
open Filter
open scoped ComplexInnerProductSpace ENNReal
namespace UV.ThermalPair.Oscillator

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

abbrev OccupationSpace (M : Type*) [NormedAddCommGroup M] :=
  lp (fun _ : ℕ => M) 2

/-- Finite occupation vectors as an actual subspace of the full ℓ² space. -/
def finiteDomain (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℂ M] :
    Submodule ℂ (OccupationSpace M) := LinearMap.range (toHilbert (M:=M))

private theorem hilbert_injective : Function.Injective (toHilbert (M:=M)) := by
  intro u v h
  ext n
  exact congrArg (fun w : OccupationSpace M => w n) h

/-- The algebraic coefficients represent each point of the domain uniquely. -/
def coefficientsEquiv : Core M ≃ₗ[ℂ] finiteDomain M := LinearEquiv.ofInjective _ hilbert_injective

private theorem hilbert_single (n : ℕ) (x : M) :
    toHilbert (Finsupp.single n x)=lp.single 2 n x := by
  apply lp.ext
  funext j
  by_cases h : j=n
  · subst j; simp [toHilbert]
  · rw [lp.single_apply_ne _ _ _ h]
    exact Finsupp.single_eq_of_ne h

theorem finiteDomain_dense : Dense ((finiteDomain M : Submodule ℂ _) : Set (OccupationSpace M)) := by
  intro v
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v)
  exact Eventually.of_forall fun s => (finiteDomain M).sum_mem fun n _ =>
    ⟨Finsupp.single n (v n),hilbert_single n (v n)⟩

theorem mem_finiteDomain_iff (v : OccupationSpace M) :
    v∈finiteDomain M ↔ (Function.support fun n => v n).Finite := by
  constructor
  · rintro ⟨u,rfl⟩
    exact u.finite_support
  · intro hv
    exact ⟨Finsupp.ofSupportFinite (fun n => v n) hv,lp.ext rfl⟩

/-- Transport an unbounded operation only on the common invariant domain. -/
def onFiniteDomain (T : Module.End ℂ (Core M)) : Module.End ℂ (finiteDomain M) :=
  coefficientsEquiv.toLinearMap.comp (T.comp coefficientsEquiv.symm.toLinearMap)

@[simp] theorem onFiniteDomain_coeff (T : Module.End ℂ (Core M)) (u : Core M) :
    onFiniteDomain T (coefficientsEquiv u)=coefficientsEquiv (T u) := by
  simp [onFiniteDomain]

private theorem coord_inner (u v : Core M) :
    ⟪coefficientsEquiv u,coefficientsEquiv v⟫=⟪toHilbert u,toHilbert v⟫ := rfl

private theorem transport_commute {S T : Module.End ℂ (Core M)} (h : Commute S T) :
    Commute (onFiniteDomain S) (onFiniteDomain T) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := coefficientsEquiv.surjective x
  simp only [Module.End.mul_apply,onFiniteDomain_coeff]
  exact congrArg coefficientsEquiv (DFunLike.congr_fun h.eq v)

/-- A symmetric operator on spectators stays symmetric where only finitely
many oscillator occupations can be populated. -/
theorem finite_spectator_symmetric {J : Module.End ℂ M} (hJ : J.IsSymmetric) :
    (onFiniteDomain (spectator J)).IsSymmetric := by
  intro x y
  obtain ⟨u,rfl⟩ := coefficientsEquiv.surjective x
  obtain ⟨v,rfl⟩ := coefficientsEquiv.surjective y
  rw [onFiniteDomain_coeff,onFiniteDomain_coeff,coord_inner,coord_inner,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  exact hJ (u n) (v n)

theorem finite_canonical_symmetric (k : ℝ) :
    (onFiniteDomain (position (M:=M) k)).IsSymmetric ∧ (onFiniteDomain (momentum (M:=M) k)).IsSymmetric := by
  constructor <;> intro x y <;> obtain ⟨u,rfl⟩ := coefficientsEquiv.surjective x <;>
    obtain ⟨v,rfl⟩ := coefficientsEquiv.surjective y <;> rw [onFiniteDomain_coeff,onFiniteDomain_coeff,coord_inner,coord_inner]
  · exact (canonical_forms_symmetric k u v).1
  · exact (canonical_forms_symmetric k u v).2

theorem finite_canonical_commutator {k : ℝ} (hk : 0<k) :
    ⁅onFiniteDomain (position (M:=M) k),onFiniteDomain (momentum (M:=M) k)⁆=Complex.I • (1:Module.End ℂ (finiteDomain M)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := coefficientsEquiv.surjective x
  change onFiniteDomain (position k) (onFiniteDomain (momentum k) (coefficientsEquiv v)) -
    onFiniteDomain (momentum k) (onFiniteDomain (position k) (coefficientsEquiv v))=Complex.I • coefficientsEquiv v
  simp only [onFiniteDomain_coeff,←map_sub,canonical_commutator hk,map_smul]

theorem finite_spectator_commutes (J : Module.End ℂ M) (k : ℝ) :
    Commute (onFiniteDomain (spectator J)) (onFiniteDomain (position k)) ∧
    Commute (onFiniteDomain (spectator J)) (onFiniteDomain (momentum k)) :=
  ⟨transport_commute (spectator_commutes J k).1,transport_commute (spectator_commutes J k).2⟩

/-- Standing-wave Hamiltonian with one genuine oscillator mode and
coefficientwise spectator operators, on the dense pre-Hilbert domain. -/
def finiteStandingHamiltonian (R J : Module.End ℂ M) (k c : ℝ) : Module.End ℂ (finiteDomain M) :=
  standingHamiltonian (onFiniteDomain (spectator R)) (onFiniteDomain (position k))
    (onFiniteDomain (momentum k)) (onFiniteDomain (spectator J)) k c

theorem finite_standing_symmetric (R J : Module.End ℂ M) (hR : R.IsSymmetric) (hJ : J.IsSymmetric)
    (k c : ℝ) : (finiteStandingHamiltonian R J k c).IsSymmetric :=
  standing_symmetric _ _ _ _ k c (finite_spectator_symmetric hR)
    (finite_canonical_symmetric k).1 (finite_canonical_symmetric k).2 (finite_spectator_symmetric hJ)
    (finite_spectator_commutes J k).1.symm

/-- Both equations use the same physical Hamiltonian, oscillator and
coefficientwise current; none of the commutator identities are assumed. -/
theorem finite_standing_equations (R J : Module.End ℂ M) {k : ℝ} (hk : 0<k) (c : ℝ) :
    let H := finiteStandingHamiltonian R J k c
    let A := onFiniteDomain (position (M:=M) k)
    let P := onFiniteDomain (momentum (M:=M) k)
    H.comp A-A.comp H=(-Complex.I) • P ∧ H.comp P-P.comp H=Complex.I • (((k^2:ℝ):ℂ) • A+(c:ℂ) • onFiniteDomain (spectator J)) :=
  standing_equations _ _ _ _ k c (finite_canonical_commutator hk)
    (finite_spectator_commutes R k).1 (finite_spectator_commutes R k).2
    (finite_spectator_commutes J k).1 (finite_spectator_commutes J k).2

theorem finite_standing_double_commutator (R J : Module.End ℂ M) {k : ℝ} (hk : 0<k) (c : ℝ) :
    let H := finiteStandingHamiltonian R J k c
    let A := onFiniteDomain (position (M:=M) k)
    let B := H.comp A-A.comp H
    H.comp B-B.comp H=((k^2:ℝ):ℂ) • A+(c:ℂ) • onFiniteDomain (spectator J) :=
  standing_double_commutator _ _ _ _ k c (finite_canonical_commutator hk)
    (finite_spectator_commutes R k).1 (finite_spectator_commutes R k).2
    (finite_spectator_commutes J k).1 (finite_spectator_commutes J k).2

theorem finite_occupation_form (R J : Module.End ℂ M) {k : ℝ} (hk : 0<k) (c : ℝ)
    (v : Core M) (B N : ℝ)
    (hr : -B≤(⟪toHilbert v,toHilbert (spectator R v)⟫).re)
    (hj : ‖toHilbert (spectator J v)‖≤N) :
    (2*occupationEnergy k v+k*‖toHilbert v‖^2)/4≤
      (⟪coefficientsEquiv v,finiteStandingHamiltonian R J k c (coefficientsEquiv v)⟫).re+B+
        (|c| *N/k)^2 := by
  have h := standing_energy_form (onFiniteDomain (spectator R)) (onFiniteDomain (position k))
    (onFiniteDomain (momentum k)) (onFiniteDomain (spectator J)) hk c
    (finite_canonical_symmetric k).1 (finite_canonical_symmetric k).2 (coefficientsEquiv v) B N
    (by simpa only [onFiniteDomain_coeff,coord_inner] using hr)
    (by simpa only [onFiniteDomain_coeff] using hj)
  rw [onFiniteDomain_coeff,onFiniteDomain_coeff] at h
  change (k^2*‖toHilbert (position k v)‖^2+‖toHilbert (momentum k v)‖^2)/4≤_ at h
  rw [oscillator_energy_identity hk] at h
  exact h

/-- The free oscillator plus its zero-point term on every finite vector.
This identity uses symmetry of both actual canonical operators on the
pre-Hilbert space, so the left side is a Hamiltonian form expectation. -/
theorem finite_free_energy {k : ℝ} (hk : 0<k) (v : Core M) :
    let D := coefficientsEquiv v
    let A := onFiniteDomain (position (M:=M) k)
    let P := onFiniteDomain (momentum (M:=M) k)
    (⟪D,((2:ℂ)⁻¹ • (P^2+((k^2:ℝ):ℂ) • A^2)) D⟫).re=occupationEnergy k v+k/2*‖toHilbert v‖^2 := by
  intro D A P
  have eq (S : Module.End ℂ (finiteDomain M)) (sym : S.IsSymmetric) :
      (⟪D,(S^2) D⟫).re=‖S D‖^2 := by
    rw [pow_two,Module.End.mul_apply,←sym]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (S D)).symm
  have q := oscillator_energy_identity hk v
  change k^2*‖coefficientsEquiv (position k v)‖^2+‖coefficientsEquiv (momentum k v)‖^2=_ at q
  rw [←onFiniteDomain_coeff,←onFiniteDomain_coeff] at q
  change k^2*‖A D‖^2+‖P D‖^2=_ at q
  rw [LinearMap.smul_apply,inner_smul_right,show (2:ℂ)⁻¹ = (((2:ℝ)⁻¹:ℝ):ℂ) by norm_num,
    Complex.re_ofReal_mul,LinearMap.add_apply,inner_add_right,Complex.add_re,LinearMap.smul_apply,
    inner_smul_right,Complex.re_ofReal_mul,eq A (finite_canonical_symmetric k).1,eq P (finite_canonical_symmetric k).2]
  linarith

/-- In occupation zero the linear coupling has zero diagonal vacuum
expectation for every spectator current. The oscillator contributes k/2
per unit of spectator norm, including in the coupled Hamiltonian. -/
theorem finite_standing_vacuum (R J : Module.End ℂ M) {k : ℝ} (hk : 0<k) (c : ℝ) (w : M) :
    let u := coefficientsEquiv (Finsupp.single 0 w)
    (⟪u,finiteStandingHamiltonian R J k c u⟫).re = k/2*‖w‖^2+(⟪w,R w⟫).re := by
  intro u
  let v : Core M := Finsupp.single 0 w
  have zeroN : occupationEnergy k v=0 := by
    have z (n : ℕ) : (k*n)*‖v n‖^2=0 := by
      by_cases h : n=0 <;> simp [v,h]
    simp only [occupationEnergy,z,tsum_zero]
  have nv : ‖toHilbert v‖=‖w‖ := by rw [hilbert_single,lp.norm_single (by norm_num)]
  have sp (T : Module.End ℂ M) : spectator T v=Finsupp.single 0 (T w) := by
    ext n
    change T (Finsupp.single 0 w n)=_
    by_cases h : n=0 <;> simp [h]
  have sr : ⟪u,onFiniteDomain (spectator R) u⟫=⟪w,R w⟫ := by
    change ⟪coefficientsEquiv v,onFiniteDomain (spectator R) (coefficientsEquiv v)⟫=_
    rw [onFiniteDomain_coeff,coord_inner,sp R,hilbert_single,hilbert_single,lp.inner_single_left,lp.single_apply,Pi.single_eq_same]
  have sj : ⟪u,((onFiniteDomain (position (M:=M) k)*onFiniteDomain (spectator J) : Module.End ℂ (finiteDomain M))) u⟫=0 := by
    change ⟪coefficientsEquiv v,onFiniteDomain (position k) (onFiniteDomain (spectator J) (coefficientsEquiv v))⟫=0
    rw [onFiniteDomain_coeff,onFiniteDomain_coeff,coord_inner,sp J,hilbert_single,lp.inner_single_left]
    change ⟪w,(position k (Finsupp.single 0 (J w))) 0⟫=0
    simp [position]
  have sc : ⟪u,((c:ℂ) • (onFiniteDomain (position (M:=M) k)*onFiniteDomain (spectator J) : Module.End ℂ (finiteDomain M))) u⟫=0 := by
    rw [LinearMap.smul_apply,inner_smul_right,sj,mul_zero]
  have fq := finite_free_energy hk v
  rw [zeroN,nv,zero_add] at fq
  change (⟪u,standingHamiltonian _ _ _ _ k c u⟫).re=_
  simp only [standingHamiltonian,LinearMap.add_apply,inner_add_right,Complex.add_re]
  rw [sr,sc,Complex.zero_re,add_zero]
  exact congrArg (fun t : ℝ => t+(⟪w,R w⟫).re) fq

end UV.ThermalPair.Oscillator
