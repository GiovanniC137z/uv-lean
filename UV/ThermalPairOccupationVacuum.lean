import UV.ThermalPairInteractionFibers
import UV.ThermalPairRealization

/-! Photon-vacuum compression of the actual convergent magnetic interaction
on the joint matter and photon occupation Hilbert space. -/

noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open UV.SectorPlane ContinuousLinearMap
open scoped ComplexInnerProductSpace ComplexConjugate

/-- Arbitrary matter state supported on the zero-photon slice. -/
def VacuumSupport (x : MatterOccupation) : Prop :=
  ∀ S n, n≠0 → x (S,n)=0

theorem vacuum_support_finite {x : MatterOccupation} (hx : VacuumSupport x) (d : ℝ) : FinitePhotonEnergy d x := by
  have eqn (z : JointOccupation) : photonEnergy d z*‖x z‖^2=0 := by
    rcases z with ⟨S,n⟩
    by_cases h : n=0
    · subst n
      simp [photonEnergy]
    · simp [hx S n h]
  simpa only [FinitePhotonEnergy,eqn] using (summable_zero : Summable (fun _ : JointOccupation => (0:ℝ)))

theorem vacuum_singleton (S : Finset PairFermionMode) (c : ℂ) :
    VacuumSupport (lp.single 2 (S,0) c : MatterOccupation) := by
  intro T n hn
  exact lp.single_apply_ne _ _ _ (fun h => hn (congrArg Prod.snd h))

theorem fiber_slice_zero {T : EndOp} (hf : Fiber T) (x : MatterOccupation) (n : MaxwellMode →₀ ℕ)
    (hx : ∀ S, x (S,n)=0) (S : Finset PairFermionMode) : T x (S,n)=0 := by
  simpa only [zero_mul] using hf x 0 n n 0 (fun s => by simpa using hx s) S

theorem fiber_vacuum_support {T : EndOp} (hf : Fiber T) {x : MatterOccupation} (hx : VacuumSupport x) :
    VacuumSupport (T x) := fun S n hn => fiber_slice_zero hf x n (fun s => hx s n hn) S

private theorem orthogonal_slice {x y : MatterOccupation} (hx : VacuumSupport x) (hy : ∀ S, y (S,0)=0) :
    ⟪x,y⟫=0 := by
  rw [lp.inner_eq_tsum]
  have h (z : JointOccupation) : inner ℂ (x z) (y z)=0 := by
    rcases z with ⟨S,n⟩
    by_cases hn : n=0
    · simp [hn,hy]
    · simp [hx S n hn]
  simp only [h,tsum_zero]

private theorem annihilates_vacuum {d : ℝ} (hd : 0<d) (x : domain d) (hx : VacuumSupport x.val)
    (i : MaxwellMode) : photonAnnihilationRow hd x x.property i=0 := by
  apply lp.ext
  funext z
  rcases z with ⟨S,n⟩
  have hn : n+Finsupp.single i 1 ≠ 0 := by
    intro h
    have e := congrArg (fun m : MaxwellMode →₀ ℕ => m i) h
    simp at e
  simp [photonAnnihilationRow_apply,hx _ _ hn]

/-- A complete magnetic operator applied to a photon-vacuum state has zero
amplitude in every zero-photon output sector, for all modes jointly. -/
theorem operator_vacuum_slice {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ)
    (J : MaxwellMode → EndOp) {M : ℝ} (hM : 0≤M) (hj : ∀ j, ‖J j‖≤M) (hf : ∀ j, Fiber (J j))
    (x : domain d) (hx : VacuumSupport x.val) (S : Finset PairFermionMode) :
    operator hd hr g J hM hj x (S,0)=0 := by
  have hz (i : MaxwellMode) : term hd r g J x i (S,0)=0 := by
    have c0 (T : Finset PairFermionMode) : creation hd x.val x.property i (T,0)=0 := by
      simp [creation,creationEntry]
    rw [term, annihilates_vacuum hd x hx i, map_zero,add_zero]
    change _*J i (creation hd x.val x.property i) (S,0)=0
    rw [fiber_slice_zero (hf i) _ _ c0 S,mul_zero]
  have hs := (term_absolute hd hr g J hM hj x).of_norm.hasSum.mapL
    (innerSL ℂ (comparisonBasis (freeOccupationEquiv (S,0))))
  simp only [innerSL_apply,comparison_basis_coordinate] at hs
  change (∑' i, term hd r g J x i) (S,0)=0
  exact hs.unique (by simpa only [hz] using (hasSum_zero : HasSum (fun _ : MaxwellMode => (0:ℂ)) 0))

/-- The all-mode magnetic contribution cancels in the commutator between
two zero-photon free eigenstates. The current need not preserve the domain
of the interacting Hamiltonian. -/
theorem occupation_vacuum_commutator {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ) (J : MaxwellMode → EndOp)
    {M : ℝ} (hM : 0≤M) (hj : ∀ j, ‖J j‖≤M) (hf : ∀ j, Fiber (J j))
    (T : EndOp) (hT : Fiber T) (x y : domain d) (hx : VacuumSupport x.val) (hy : VacuumSupport y.val)
    (Hx Hy : MatterOccupation) (Ex Ey : ℝ)
    (hX : Hx=(Ex:ℂ) • x.val+operator hd hr g J hM hj x)
    (hY : Hy=(Ey:ℂ) • y.val+operator hd hr g J hM hj y) :
    ⟪Hx,T y.val⟫-⟪x.val,T Hy⟫=((Ex-Ey:ℝ):ℂ)*⟪x.val,T y.val⟫ := by
  let W := operator hd hr g J hM hj
  have w (z : domain d) (hz : VacuumSupport z.val) (S) : W z (S,0)=0 :=
    operator_vacuum_slice hd hr g J hM hj hf z hz S
  have l : ⟪W x,T y.val⟫=0 := inner_eq_zero_symm.mp (orthogonal_slice (fiber_vacuum_support hT hy) (w x hx))
  have rr : ⟪x.val,T (W y)⟫=0 := orthogonal_slice hx (fiber_slice_zero hT (W y) 0 (w y hy))
  rw [hX,hY,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,l,rr,Complex.conj_ofReal]
  push_cast
  ring

/-- The resolvent identity supplied by the actual Hamiltonian realization
gives its action on every free-energy eigenvector. -/
theorem realized_free_eigen_action {d m a : ℝ} (ha : 0<a)
    (D : Submodule ℂ MatterOccupation) (H : D →ₗ[ℂ] MatterOccupation) (W : domain d →ₗ[ℂ] MatterOccupation)
    (action : ∀ z : MatterOccupation, ∃ hz : physicalFreeResolvent d m ha z ∈ D,
      H ⟨physicalFreeResolvent d m ha z,hz⟩ =
        z-(a:ℂ) • physicalFreeResolvent d m ha z +W (freeResolventToPhotonDomain d m ha z))
    (x : domain d) (E : ℝ) (eig : ∀ z : JointOccupation, x.val z≠0 → physicalFreeEnergy d m z=E) :
    ∃ hx : x.val ∈ D, H ⟨x.val,hx⟩=(E:ℂ) • x.val+W x := by
  let z := ((a+E:ℝ):ℂ) • x.val
  have inv : physicalFreeResolvent d m ha z=x.val := by
    apply lp.ext
    funext i
    have nz := (add_pos_of_pos_of_nonneg ha (physical_nonnegative d m i)).ne'
    change (((a+physicalFreeEnergy d m i)⁻¹:ℝ):ℂ)*(((a+E:ℝ):ℂ)*x.val i)=x.val i
    by_cases h : x.val i=0
    · simp [h]
    · rw [←eig i h,←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ nz,Complex.ofReal_one,one_mul]
  obtain ⟨h,eqn⟩ := action z
  have ex : freeResolventToPhotonDomain d m ha z=x := Subtype.ext inv
  rw [ex] at eqn
  obtain ⟨hx,form⟩ : ∃ hx : x.val∈D, H ⟨x.val,hx⟩=z-(a:ℂ) • x.val +W x := by
    simpa only [inv] using (show ∃ hx : physicalFreeResolvent d m ha z∈D,
      H ⟨_,hx⟩=z-(a:ℂ) • physicalFreeResolvent d m ha z +W x from ⟨h,eqn⟩)
  refine ⟨hx,form.trans ?_⟩
  simp [z,add_smul]

private theorem physicalFreeEnergy_photon_vacuum (d m : ℝ) (S : Finset PairFermionMode) :
    physicalFreeEnergy d m (S,0)=∑ i∈S, referenceEnergy d m (.inl i) := by
  let f : PairFermionMode →₀ ℕ := Finsupp.indicator S (fun _ _ => 1)
  have sup : f.support=S := by ext i; simp [f,Finsupp.mem_support_iff]
  simp only [physicalFreeEnergy,photonEnergy,Finsupp.sum_zero_index,add_zero]
  change (∑ i∈f.support, (f i:ℝ)*referenceEnergy d m (.inl i))=_
  rw [sup]
  exact Finset.sum_congr rfl (fun i hi => by simp [f,Finsupp.indicator_apply,hi])

theorem physicalFreeEnergy_empty (d m : ℝ) : physicalFreeEnergy d m (∅,0)=0 := by
  rw [physicalFreeEnergy_photon_vacuum,Finset.sum_empty]

/-- Pauli occupations of the opposite spin/species slots remain distinct
even if the particle and hole have coincident spatial momenta. -/
theorem physicalFreeEnergy_pair (d m : ℝ) (s t : Fin 2) (p q : OrderedHopWinding) :
    physicalFreeEnergy d m ({(s.castAdd 2,p),(Fin.natAdd 2 t,q)},0) =
      Real.sqrt (m^2+‖orderedTorusMomentum (fun _ => d) p‖^2) +
      Real.sqrt (m^2+‖orderedTorusMomentum (fun _ => d) q‖^2) := by
  have slots : s.castAdd 2 ≠ Fin.natAdd 2 t := by intro e; have h := congrArg Fin.val e; simp at h; omega
  have sep : ((s.castAdd 2,p):PairFermionMode) ≠ (Fin.natAdd 2 t,q) := fun e => slots (congrArg Prod.fst e)
  rw [physicalFreeEnergy_photon_vacuum,Finset.sum_pair sep]
  rfl

theorem physicalFreeEnergy_pair_pos (d : ℝ) {m : ℝ} (hm : 0<m) (s t : Fin 2) (p q : OrderedHopWinding) :
    0<physicalFreeEnergy d m ({(s.castAdd 2,p),(Fin.natAdd 2 t,q)},0) := by
  rw [physicalFreeEnergy_pair]
  positivity

end UV.ThermalPair.Smeared.Interaction
