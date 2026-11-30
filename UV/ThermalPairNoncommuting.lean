import UV.ThermalPairTransitions
import UV.ThermalPairContinuum
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Detecting a nonzero upward Lehmann transition by a commutator form.
The Hamiltonian may be unbounded. Its domain contains the test vectors
and a complete eigenbasis; the current acts boundedly on the whole space. -/
noncomputable section
open scoped ComplexInnerProductSpace
namespace UV.ThermalPair

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A nonzero form witness suffices even when the current need not preserve
the Hamiltonian domain. The two basis expansions are performed successively,
so rearrangement of a double spectral series is unnecessary. -/
theorem upward_of_commutator_form (D : Submodule ℂ H) (K : D →ₗ[ℂ] H)
    (hs : ∀ x y : D, ⟪K x,(y:H)⟫=⟪(x:H),K y⟫)
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (hd : ∀ i, b i∈D)
    (he : ∀ i, K ⟨b i,hd i⟩=(E i:ℂ) • b i)
    (J : H →L[ℂ] H) (hJ : J.toLinearMap.IsSymmetric) (x y : D)
    (hw : ⟪K x,J (y:H)⟫-⟪(x:H),J (K y)⟫≠0) :
    ∃ ij : Upward E, ⟪b ij.val.1,J (b ij.val.2)⟫≠0 := by
  classical
  have adj (a d : H) : ⟪J a,d⟫=⟪a,J d⟫ := hJ a d
  by_contra! no
  have off (i j) (hne : E i≠E j) : ⟪b i,J (b j)⟫=0 := by
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact no ⟨(i,j),hij⟩
    · have hz : ⟪b j,J (b i)⟫=0 := no ⟨(j,i),hji⟩
      rw [←adj (b j) (b i)] at hz
      exact inner_eq_zero_symm.mp hz
  have hleft (z : D) (i) : ⟪K z,b i⟫=(E i:ℂ)*⟪(z:H),b i⟫ := by
    have h := hs z ⟨b i,hd i⟩
    simpa only [he,inner_smul_right] using h
  have hright (z : D) (i) : ⟪b i,K z⟫=(E i:ℂ)*⟪b i,(z:H)⟫ := by
    have h := (hs ⟨b i,hd i⟩ z).symm
    simpa only [he,inner_smul_left,Complex.conj_ofReal] using h
  have row (i) : ⟪b i,J (K y)⟫=(E i:ℂ)*⟪b i,J (y:H)⟫ := by
    rw [←adj (b i) (K y),←adj (b i) (y:H),
      ←b.tsum_inner_mul_inner (J (b i)) (K y),←b.tsum_inner_mul_inner (J (b i)) (y:H),←tsum_mul_left]
    apply tsum_congr
    intro j
    rw [hright,show ⟪J (b i),b j⟫=⟪b i,J (b j)⟫ from hJ _ _]
    by_cases eq : E i=E j
    · rw [eq]; ring
    · simp [off _ _ eq]
  apply hw
  apply sub_eq_zero.mpr
  rw [←b.tsum_inner_mul_inner (K x) (J (y:H)),←b.tsum_inner_mul_inner (x:H) (J (K y))]
  apply tsum_congr
  intro i
  rw [hleft,row]
  ring

/-- With an invariant operator core, the noncommutator test supplies the
upward element in the oscillator spectral theorem, including positivity of
the photon measure off the free mode at nonzero charge. -/
theorem commutator_forces_photon_spread (D : Submodule ℂ H)
    (K X I : D →ₗ[ℂ] D) (hs : K.IsSymmetric) (J : H →L[ℂ] H)
    (hJ : J.toLinearMap.IsSymmetric) (hi : ∀ z : D, (I z:H)=J (z:H))
    (b : HilbertBasis ι ℂ H) (E : ι → ℝ) (hd : ∀ i, b i∈D)
    (he : ∀ i, K ⟨b i,hd i⟩=(E i:ℂ) • ⟨b i,hd i⟩)
    (x y : D) (hw : ⟪K x,I y⟫-⟪x,I (K y)⟫≠0)
    {β Z k c : ℝ} (hβ : 0<β) (hZ : 0<Z) (hc : c≠0)
    (hcomm : let Y := K.comp X-X.comp K
      K.comp Y-Y.comp K=((k^2:ℝ):ℂ) • X+(c:ℂ) • I) :
    0 < gibbsSpectrum β Z E (fun i j =>
      inner ℂ (b i) ((X ⟨b j,hd j⟩:D):H)) (({k^2} : Set ℝ)ᶜ) := by
  let v := fun i => (⟨b i,hd i⟩ : D)
  obtain ⟨ij,hij⟩ := upward_of_commutator_form D (D.subtype.comp K) hs b E hd
    (fun i => congrArg Subtype.val (he i)) J hJ x y (by
      change ⟪(K x:H),J (y:H)⟫-⟪(x:H),J (K y:H)⟫≠0
      rwa [←hi,←hi])
  apply (oscillator_transition_spectrum hβ hZ k c K X I hs v E he hcomm).2 hc ij
  change ⟪b ij.val.1,(I (v ij.val.2):H)⟫≠0
  rw [hi]
  exact hij

/-- Bosonic occupations with arbitrary matter coefficients. -/
abbrev MatterPhoton (κ M : Type*) [NormedAddCommGroup M] :=
  lp (fun _ : κ →₀ ℕ => M) 2

variable {κ M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- Insert a matter state with zero photons. -/
noncomputable def inVacuum (x : M) : MatterPhoton κ M := by
  classical
  exact lp.single 2 0 x

/-- Insert a matter state with precisely one photon of the indicated mode. -/
noncomputable def withPhoton (i : κ) (x : M) : MatterPhoton κ M := by
  classical
  exact lp.single 2 (Finsupp.single i 1) x

theorem inVacuum_inner (x y : M) : ⟪inVacuum (κ := κ) x,inVacuum y⟫=⟪x,y⟫ := by
  classical
  simp only [inVacuum,lp.inner_single_left,lp.single_apply_self]

/-- Any convergent first-photon wave, including one with matter-dependent
coefficients, has vanishing vacuum projection. -/
theorem vacuum_inner_cloud (x : M) {f : κ → M} {w : MatterPhoton κ M}
    (hw : HasSum (fun i => withPhoton i (f i)) w) : ⟪inVacuum x,w⟫=0 := by
  classical
  have orth (i : κ) : ⟪inVacuum x,withPhoton i (f i)⟫=0 := by
    have h : (0 : κ →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp only [inVacuum,withPhoton,lp.inner_single_left,lp.single_apply_ne 2 _ _ h,
      inner_zero_right]
  have z : HasSum (fun _ : κ => (0 : ℂ)) ⟪inVacuum x,w⟫ := by
    simpa only [innerSL_apply, orth] using hw.mapL (innerSL ℂ (inVacuum x))
  exact z.unique hasSum_zero

/-- Evaluate the interacting commutator on the free pair and empty states.
The two interaction vectors can be independent infinite one-photon waves.
The matrix element only involves the free pair energy and the matter current. -/
theorem vacuum_pair_commutator
    (D : Submodule ℂ (MatterPhoton κ M)) (K : D →ₗ[ℂ] MatterPhoton κ M)
    (J : MatterPhoton κ M →L[ℂ] MatterPhoton κ M) (hJ : J.toLinearMap.IsSymmetric)
    (pair empty jp je : M) (hp : inVacuum pair ∈ D) (h0 : inVacuum empty ∈ D)
    (E₁ E₂ : ℝ) {pwave ewave : MatterPhoton κ M} {fp fe : κ → M}
    (hpw : HasSum (fun i => withPhoton i (fp i)) pwave)
    (hew : HasSum (fun i => withPhoton i (fe i)) ewave)
    (hkp : K ⟨inVacuum pair,hp⟩=((E₁+E₂:ℝ):ℂ) • inVacuum pair+pwave)
    (hke : K ⟨inVacuum empty,h0⟩=ewave)
    (hjp : J (inVacuum pair)=inVacuum jp) (hje : J (inVacuum empty)=inVacuum je) :
    ⟪K ⟨inVacuum pair,hp⟩,J (inVacuum empty)⟫-
        ⟪inVacuum pair,J (K ⟨inVacuum empty,h0⟩)⟫ =
      ((E₁+E₂:ℝ):ℂ)*⟪pair,je⟫ := by
  have adj : ⟪inVacuum pair,J ewave⟫=⟪J (inVacuum pair),ewave⟫ :=
    (hJ _ _).symm
  have hw : ⟪pwave,inVacuum je⟫=0 := inner_eq_zero_symm.mp (vacuum_inner_cloud je hpw)
  rw [hke,adj,hjp,hje,hkp,inner_add_left,inner_smul_left,Complex.conj_ofReal,
    inVacuum_inner,hw,vacuum_inner_cloud jp hew,add_zero,sub_zero]

/-- The spin trace supplies an actual nonvanishing spin pair in every
unit polarization whenever the common smearing coefficient is nonzero. -/
theorem exists_nonzero_pair_spin (u : SectorPlane.UnitVector ChargeSpatialMomentum)
    {a : ℂ} (ha : a≠0) : ∃ s t, a*spinPair u s t≠0 := by
  classical
  by_contra! h
  have hz (s t) : spinPair u s t=0 := (mul_eq_zero.mp (h s t)).resolve_left ha
  have weight := unit_spin_pair_weight u
  simp [spinPairWeight,hz] at weight

/-- With the specified free pair and vacuum actions of the interacting
Hamiltonian and the standing current, a nonzero matrix element exists in
the *interacting* eigenbasis. No overlap between that basis and any fixed
free basis vector is prescribed. -/
theorem upward_of_pair_vacuum
    (D : Submodule ℂ (MatterPhoton κ M)) (K : D →ₗ[ℂ] MatterPhoton κ M)
    (hs : ∀ x y : D, ⟪K x,(y:MatterPhoton κ M)⟫=⟪(x:MatterPhoton κ M),K y⟫)
    (J : MatterPhoton κ M →L[ℂ] MatterPhoton κ M) (hJ : J.toLinearMap.IsSymmetric)
    (b : HilbertBasis ι ℂ (MatterPhoton κ M)) (E : ι → ℝ) (hd : ∀ i, b i∈D)
    (he : ∀ i, K ⟨b i,hd i⟩=(E i:ℂ) • b i)
    (u : SectorPlane.UnitVector ChargeSpatialMomentum) {a : ℂ} (ha : a≠0)
    (pair jp : Fin 2 → Fin 2 → M) (empty je : M)
    (hp : ∀ s t, inVacuum (pair s t) ∈ D) (h0 : inVacuum empty ∈ D)
    (E₁ E₂ : ℝ) (hgap : 0<E₁+E₂)
    (pw : Fin 2 → Fin 2 → MatterPhoton κ M) (ew : MatterPhoton κ M)
    (fp : Fin 2 → Fin 2 → κ → M) (fe : κ → M)
    (hpw : ∀ s t, HasSum (fun i => withPhoton i (fp s t i)) (pw s t))
    (hew : HasSum (fun i => withPhoton i (fe i)) ew)
    (hkp : ∀ s t, K ⟨inVacuum (pair s t),hp s t⟩=
      ((E₁+E₂:ℝ):ℂ) • inVacuum (pair s t)+pw s t)
    (hke : K ⟨inVacuum empty,h0⟩=ew)
    (hjp : ∀ s t, J (inVacuum (pair s t))=inVacuum (jp s t))
    (hje : J (inVacuum empty)=inVacuum je)
    (hspin : ∀ s t, ⟪pair s t,je⟫=a*spinPair u s t) :
    ∃ ij : Upward E, ⟪b ij.val.1,J (b ij.val.2)⟫≠0 := by
  obtain ⟨s,t,hst⟩ := exists_nonzero_pair_spin u ha
  apply upward_of_commutator_form D K hs b E hd he J hJ
    ⟨inVacuum (pair s t),hp s t⟩ ⟨inVacuum empty,h0⟩
  rw [vacuum_pair_commutator D K J hJ _ _ _ _ (hp s t) h0 E₁ E₂
    (hpw s t) hew (hkp s t) hke (hjp s t) hje,hspin]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hgap.ne') hst

end UV.ThermalPair
