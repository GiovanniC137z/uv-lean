import UV.ThermalPairSmearedCAR

/-! Maxwell annihilation on the matter-photon occupation space and its
energy form for the two polarizations of every nonzero torus momentum. -/

noncomputable section
namespace UV.ThermalPair.Smeared
open UV.SectorPlane Real MeasureTheory
open scoped ComplexInnerProductSpace

abbrev JointOccupation := Finset PairFermionMode × (MaxwellMode →₀ ℕ)

/-- Full photon frequency. The free thermal comparison uses half this energy. -/
def photonFrequency (d : ℝ) (j : MaxwellMode) : ℝ :=
  ‖orderedTorusMomentum (fun _ => d) j.2.val‖

theorem photonFrequency_pos {d : ℝ} (hd : 0 < d) (j : MaxwellMode) : 0 < photonFrequency d j := by
  apply norm_pos_iff.mpr
  intro h
  apply j.2.property
  funext i
  have hc := congrArg (fun p : Spatial => p i) h
  change d*(j.2.val i : ℝ)=0 at hc
  exact_mod_cast (mul_eq_zero.mp hc).resolve_left hd.ne'

def photonEnergy (d : ℝ) (z : JointOccupation) : ℝ :=
  z.2.sum (fun j n => photonFrequency d j * (n : ℝ))

def FinitePhotonEnergy (d : ℝ) (ψ : MatterOccupation) : Prop :=
  Summable (fun z => photonEnergy d z * ‖ψ z‖^2)

theorem finitePhotonEnergy_of_finite_support (d : ℝ) (ψ : MatterOccupation)
    (s : Finset JointOccupation) (hs : ∀ z ∉ s, ψ z=0) : FinitePhotonEnergy d ψ :=
  summable_of_ne_finset_zero (s:=s) fun z hz => by simp [hs z hz]

private def raisePhoton (j : MaxwellMode) (z : JointOccupation) : JointOccupation :=
  (z.1, z.2 + Finsupp.single j 1)

private theorem raisePhoton_injective (j : MaxwellMode) : Function.Injective (raisePhoton j) := by
  intro z w h
  have he := Prod.ext_iff.mp h
  exact Prod.ext he.1 (add_right_cancel he.2)

private theorem mem_range_raise (j : MaxwellMode) (z : JointOccupation) (hz : z.2 j ≠ 0) :
    z ∈ Set.range (raisePhoton j) := by
  refine ⟨(z.1,z.2 - Finsupp.single j 1), Prod.ext rfl ?_⟩
  apply tsub_add_cancel_of_le
  intro i
  by_cases hi : j=i
  · subst i
    simpa using Nat.one_le_iff_ne_zero.mpr hz
  · change Finsupp.single j (1:ℕ) i ≤ z.2 i
    rw [Finsupp.single_eq_of_ne (Ne.symm hi)]
    exact Nat.zero_le _

/-- The coefficient at an output occupation evaluates the input with one
extra photon of this mode. All fermionic slots are unchanged. -/
def annihilationEntry (j : MaxwellMode) (ψ : MatterOccupation) (z : JointOccupation) : ℂ :=
  (sqrt ((z.2 j : ℝ)+1) : ℂ) * ψ (raisePhoton j z)

private def modeMass (ψ : MatterOccupation) (z : JointOccupation) (j : MaxwellMode) : ℝ :=
  (z.2 j : ℝ) * ‖ψ z‖^2

private theorem weighted_occupation_sum (d : ℝ) (ψ : MatterOccupation) (z : JointOccupation) :
    HasSum (fun j => photonFrequency d j * modeMass ψ z j) (photonEnergy d z * ‖ψ z‖^2) := by
  have hs : HasSum (fun j => photonFrequency d j * (z.2 j:ℝ)) (photonEnergy d z) := by
    apply hasSum_sum_of_ne_finset_zero (s:=z.2.support)
    intro j hj
    simp [Finsupp.notMem_support_iff.mp hj]
  simpa only [modeMass,mul_assoc] using hs.mul_right (‖ψ z‖^2)

private theorem weighted_table {d : ℝ} {ψ : MatterOccupation} (hψ : FinitePhotonEnergy d ψ) :
    Summable (Function.uncurry (fun z j => photonFrequency d j * modeMass ψ z j)) := by
  apply (summable_prod_of_nonneg (fun z => mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))).mpr
  exact ⟨fun z => (weighted_occupation_sum d ψ z).summable,
    hψ.congr (fun z => (weighted_occupation_sum d ψ z).tsum_eq.symm)⟩

private theorem modeMass_summable {d : ℝ} (hd : 0<d) {ψ : MatterOccupation}
    (hψ : FinitePhotonEnergy d ψ) (j : MaxwellMode) : Summable (fun z => modeMass ψ z j) := by
  have hs : Summable (fun z => photonFrequency d j * modeMass ψ z j) := (weighted_table hψ).prod_symm.prod_factor j
  simpa only [←mul_assoc,inv_mul_cancel₀ (photonFrequency_pos hd j).ne',one_mul] using
    hs.mul_left (photonFrequency d j)⁻¹

private theorem annihilation_entry_sum {d : ℝ} (hd : 0<d) {ψ : MatterOccupation}
    (hψ : FinitePhotonEnergy d ψ) (j : MaxwellMode) :
    HasSum (fun z => ‖annihilationEntry j ψ z‖^2) (∑' z, modeMass ψ z j) := by
  have hz (z : JointOccupation) (h : z ∉ Set.range (raisePhoton j)) : modeMass ψ z j=0 := by
    have he : z.2 j=0 := by_contra fun hn => h (mem_range_raise j z hn)
    simp [modeMass,he]
  have hs := ((raisePhoton_injective j).hasSum_iff hz).mpr (modeMass_summable hd hψ j).hasSum
  apply hs.congr_fun
  intro z
  simp [modeMass,annihilationEntry,raisePhoton,mul_pow,
    Complex.norm_real,abs_of_nonneg (sqrt_nonneg _),sq_sqrt (by positivity : 0≤(z.2 j : ℝ)+1)]

/-- The Maxwell annihilation row on the entire free photon form domain. -/
def photonAnnihilationRow {d : ℝ} (hd : 0<d) (ψ : MatterOccupation) (hψ : FinitePhotonEnergy d ψ)
    (j : MaxwellMode) : MatterOccupation :=
  ⟨annihilationEntry j ψ, memℓp_gen (by simpa using (annihilation_entry_sum hd hψ j).summable)⟩

theorem photonAnnihilationRow_apply {d : ℝ} (hd : 0<d) (ψ : MatterOccupation)
    (hψ : FinitePhotonEnergy d ψ) (j : MaxwellMode) (s : Finset PairFermionMode) (n : MaxwellMode →₀ ℕ) :
    photonAnnihilationRow hd ψ hψ j (s,n) = (sqrt ((n j : ℝ)+1) : ℂ) * ψ (s,n+Finsupp.single j 1) := rfl

private theorem annihilation_norm {d : ℝ} (hd : 0<d) {ψ : MatterOccupation} (hψ : FinitePhotonEnergy d ψ)
    (j : MaxwellMode) : ‖photonAnnihilationRow hd ψ hψ j‖^2 = ∑' z, modeMass ψ z j := by
  have hx : HasSum (fun z => ‖annihilationEntry j ψ z‖^2) (‖photonAnnihilationRow hd ψ hψ j‖^2) := by
    simpa using (lp.hasSum_norm (p:=2) (by norm_num) (photonAnnihilationRow hd ψ hψ j))
  exact hx.unique (annihilation_entry_sum hd hψ j)

/-- The annihilation rows' energy is exactly the diagonal free Maxwell form
on every state in that form domain, including superpositions of occupations. -/
theorem photon_rows_energy {d : ℝ} (hd : 0<d) {ψ : MatterOccupation} (hψ : FinitePhotonEnergy d ψ) :
    HasSum (fun j => photonFrequency d j * ‖photonAnnihilationRow hd ψ hψ j‖^2)
      (∑' z, photonEnergy d z * ‖ψ z‖^2) := by
  have ht := weighted_table hψ
  have row (j : MaxwellMode) : (∑' z, photonFrequency d j * modeMass ψ z j) =
      photonFrequency d j * ‖photonAnnihilationRow hd ψ hψ j‖^2 := by
    rw [annihilation_norm hd hψ,tsum_mul_left]
  have eqn : (∑' j, ∑' z, photonFrequency d j * modeMass ψ z j) = ∑' z, photonEnergy d z * ‖ψ z‖^2 := by
    rw [ht.tsum_comm]
    exact tsum_congr (fun z => (weighted_occupation_sum d ψ z).tsum_eq)
  exact eqn ▸ (ht.prod_symm.prod.hasSum.congr_fun (fun j => (row j).symm))

/-- The current form estimate with physical frequencies and true bosonic
annihilators of the input state. The spatial projection is any orthonormal
system indexed by the nonzero polarized Maxwell modes. -/
theorem projected_maxwell_fock_form {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (u : MaxwellMode → Lp ℂ 2 μ) (hu : Orthonormal ℂ u) {d V κ : ℝ}
    (hd : 0<d) (hV : 0<V) (hκ : 0<κ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Set.Ioc (0:ℝ) 1, ∀ ψ : MatterOccupation, ‖ψ‖=1 →
      ∀ (hψ : FinitePhotonEnergy d ψ) (pos : X → ChargeSpatialMomentum) (dir : X → UnitVector ChargeSpatialMomentum),
      Measurable pos → Measurable dir → ∀ g : ℝ,
      let J := fun x => torusCurrent d V κ r (pos x) (dir x)
      let f := fun x => (J x+(J x).adjoint) ψ
      let k := photonFrequency d
      let a := photonAnnihilationRow hd ψ hψ
      let E := ∑' z, photonEnergy d z * ‖ψ z‖^2
      let W := fun i => sqrt 2*g*exp (-r*k i)*sqrt (k i)*(⟪a i,currentMode (u i) f⟫).re
      Summable (fun i => |W i|) ∧ E/2-g^2*μ.real Set.univ*C/r^3 ≤ E + ∑' i, W i := by
  obtain ⟨C,hC,budget⟩ := projected_fock_form u hu hd hV hκ
  refine ⟨C,hC,?_⟩
  intro r hr ψ hunit hψ pos dir hp hv g
  have energy := photon_rows_energy hd hψ
  have bound := budget r hr ψ hunit pos dir hp hv (photonFrequency d) (photonAnnihilationRow hd ψ hψ) g
    (fun _ => norm_nonneg _) energy.summable
  dsimp only at bound ⊢
  rw [energy.tsum_eq] at bound
  exact bound

end UV.ThermalPair.Smeared
