import UV.ThermalCompactSpectrum
import UV.ThermalPairGibbsMoments
import UV.UnboundedSourceInverse
import UV.ContinueSourceReviewSchur

/-! Shifted inverse energies, their actual operator domain, and the
finite-volume partition comparison on the resulting interacting basis. -/
noncomputable section
open Set Real
open scoped ComplexInnerProductSpace

namespace UV.ThermalPair
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hamiltonian obtained from a compact positive resolvent by undoing
its real spectral shift, on the image of that resolvent. -/
def thermalShiftedInverse (T : H →L[ℂ] H) (hinj : Function.Injective T) (shift : ℝ) : H →ₗ.[ℂ] H :=
  SectorPlane.closingBoundedPerturb (sourceRangeInverse T hinj) ((-(shift:ℂ)) • (1 : H →L[ℂ] H))

theorem thermal_shifted_selfAdjoint (T : H →L[ℂ] H) (hinj : Function.Injective T)
    (self : IsSelfAdjoint T) (shift : ℝ) : IsSelfAdjoint (thermalShiftedInverse T hinj shift) := by
  apply SectorPlane.closing_selfAdjoint_bounded_perturb _ (sourceRangeInverse_selfAdjoint self hinj)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪(-(shift:ℂ)) • x,y⟫=⟪x,(-(shift:ℂ)) • y⟫
  simp only [inner_smul_left,inner_smul_right,map_neg,Complex.conj_ofReal]

/-- The complete orthonormal set of positive resolvent eigenvectors lies
in the actual operator domain. Its Hamiltonian energies are the reciprocal
eigenvalues minus the shift. Indices count multiplicities and are countable. -/
theorem compact_resolvent_hamiltonian_basis (T : H →L[ℂ] H) (hinj : Function.Injective T)
    (hc : IsCompactOperator T) (self : IsSelfAdjoint T) (positive : ∀ x,0≤(⟪x,T x⟫).re)
    (shift : ℝ) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (e : ι → ℝ),
      (∀ i, 0<e i ∧ T (b i)=(e i:ℂ) • b i) ∧
      (∀ i, ∃ hi : b i ∈ (thermalShiftedInverse T hinj shift).domain,
        thermalShiftedInverse T hinj shift ⟨b i,hi⟩ = (((e i)⁻¹-shift:ℝ):ℂ) • b i) := by
  have pos : T.toLinearMap.IsPositive := ⟨self.isSymmetric,fun x => by
    change 0 ≤ RCLike.re (inner ℂ (T x) x)
    rw [inner_re_symm]
    exact positive x⟩
  obtain ⟨ι,b,e,h⟩ := compact_positive_eigenbasis T hc pos hinj
  refine ⟨ι,compact_resolvent_countable T hc b e (fun i => (h i).1) (fun i => (h i).2), b,e,h,?_⟩
  intro i
  let x := (((e i)⁻¹:ℝ):ℂ) • b i
  have hpre : T x=b i := by
    dsimp only [x]; rw [map_smul,(h i).2,smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ (h i).1.ne',Complex.ofReal_one,one_smul]
  have mem : b i ∈ (sourceRangeInverse T hinj).domain := ⟨x,hpre⟩
  have he : sourceRangeInverse T hinj ⟨b i,mem⟩=x :=
    hinj ((sourceRangeInverse_left T hinj ⟨b i,mem⟩).trans hpre.symm)
  refine ⟨mem,?_⟩
  change sourceRangeInverse T hinj ⟨b i,mem⟩+ (-(shift:ℂ)) • b i = _
  rw [he]
  change (((e i)⁻¹:ℝ):ℂ) • b i+(-(shift:ℂ)) • b i=_
  rw [←add_smul,←sub_eq_add_neg,←Complex.ofReal_sub]

/-- The thermal partition of this particular interacting Hamiltonian is
summable at half inverse temperature as soon as its normalized operator
domain vectors obey the stated comparison with the free Fock energy form. -/
theorem compact_resolvent_gibbs_basis (T : H →L[ℂ] H) (hinj : Function.Injective T)
    (hc : IsCompactOperator T) (self : IsSelfAdjoint T) (positive : ∀ x,0≤(⟪x,T x⟫).re)
    (shift cost : ℝ) (f : HilbertBasis FreeOccupation ℂ H) {d m β : ℝ}
    (hd : 0<d) (hm : 0<m) (hβ : 0<β)
    (domainForm : ∀ v : (thermalShiftedInverse T hinj shift).domain, ‖(v:H)‖=1 →
      Summable (fun j => ‖⟪f j,(v:H)⟫‖^2*freeEnergy d m j) ∧
      (∑' j, ‖⟪f j,(v:H)⟫‖^2*freeEnergy d m j)/2-cost ≤
        (⟪(v:H),thermalShiftedInverse T hinj shift v⟫).re) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ H) (E : ι → ℝ),
      (∀ i, ∃ hi : b i ∈ (thermalShiftedInverse T hinj shift).domain,
        thermalShiftedInverse T hinj shift ⟨b i,hi⟩=(E i:ℂ) • b i) ∧
      Summable (fun i => exp (-(β/2)*E i)) := by
  classical
  obtain ⟨ι,count,b,e,_,eig⟩ := compact_resolvent_hamiltonian_basis T hinj hc self positive shift
  choose mem action using eig
  let E := fun i => (e i)⁻¹-shift
  have he (i) : thermalShiftedInverse T hinj shift ⟨b i, mem i⟩ = (E i:ℂ) • b i := action i
  refine ⟨ι,count,b,E,fun i => ⟨mem i,he i⟩,?_⟩
  have hp (i : ι) := domainForm ⟨b i,mem i⟩ (b.orthonormal.norm_eq_one i)
  apply half_gibbs_from_free_form f b hβ hd hm cost E (fun i => (hp i).1)
  intro i
  have hi := (hp i).2
  have ue : ⟪b i,b i⟫=(1:ℂ) := by simp [orthonormal_iff_ite.mp b.orthonormal]
  simpa only [he i,inner_smul_right,ue,mul_one,Complex.ofReal_re] using hi

end UV.ThermalPair
