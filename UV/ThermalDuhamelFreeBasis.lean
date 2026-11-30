import UV.ThermalDuhamelOccupation
import UV.ThermalDuhamelDiagonal
import UV.ThermalPairCARTrace

/-! Identify the free Gibbs eigenbasis with the occupation states used
by the CAR and photon calculations. Both constructions use the full
physical free energy, including the full photon energy. -/

noncomputable section
namespace UV.ThermalPair.Smeared
open Real Duhamel
open scoped ComplexInnerProductSpace

variable {d m β : ℝ}

theorem comparison_basis_ket (j : FreeOccupation) :
    comparisonBasis j = CARTrace.ket (freeOccupationEquiv.symm j) := by
  classical
  apply lp.ext
  funext z
  rw [← comparison_basis_coordinate (comparisonBasis j) z, ←HilbertBasis.repr_apply_apply,
    HilbertBasis.repr_self, CARTrace.ket, lp.single_apply,lp.single_apply]
  by_cases hz : freeOccupationEquiv z=j
  · have he : z=freeOccupationEquiv.symm j := freeOccupationEquiv.eq_symm_apply.mpr hz
    subst z
    rw [Pi.single_eq_same]
    exact (congrArg (fun a : FreeOccupation => (Pi.single j (1:ℂ) : FreeOccupation → ℂ) a) hz).trans
      (by simp only [Pi.single_eq_same])
  · have hn : z≠freeOccupationEquiv.symm j := fun h => hz (freeOccupationEquiv.eq_symm_apply.mp h)
    simp [hz,hn]

private theorem kinetic_ket (w : JointOccupation) (z : JointOccupation) :
    (physicalFreeEnergy d m z:ℂ)*CARTrace.ket w z =
      ((physicalFreeEnergy d m w:ℂ) • CARTrace.ket w : MatterOccupation) z := by
  classical
  change (physicalFreeEnergy d m z:ℂ)*CARTrace.ket w z =
    (physicalFreeEnergy d m w:ℂ)*CARTrace.ket w z
  by_cases h : z=w
  · rw [h]
  · simp [CARTrace.ket,lp.single_apply,h]

private theorem occupation_ket_eigen (T : OccupationDynamics d m β
      (0 : Interaction.domain d →ₗ[ℂ] MatterOccupation)) (j : FreeOccupation) :
    ∃ h : comparisonBasis j ∈ T.H.domain,
      T.H ⟨comparisonBasis j,h⟩ = (physicalFreeEnergy d m (freeOccupationEquiv.symm j):ℂ) • comparisonBasis j := by
  let w := freeOccupationEquiv.symm j
  have hv : CARTrace.ket w ∈ T.H.domain := (T.domain _).2 (by
    simpa only [kinetic_ket] using lp.memℓp ((physicalFreeEnergy d m w:ℂ) • CARTrace.ket w))
  rw [comparison_basis_ket]
  refine ⟨hv,?_⟩
  apply lp.ext
  funext z
  rw [T.coordinate]
  exact (add_zero _).trans (kinetic_ket w z)

/-- Equip the same zero-coupling Hamiltonian with the canonical free
occupation basis used in the Wick trace. -/
def occupationInFreeBasis (T : OccupationDynamics d m β
      (0 : Interaction.domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β) : OccupationDynamics d m β 0 := by
  let E (j : FreeOccupation) := physicalFreeEnergy d m (freeOccupationEquiv.symm j)
  have hs : Summable (fun z : JointOccupation => exp (-(β/2)*E (freeOccupationEquiv z))) := by
    simpa only [E,Equiv.symm_apply_apply] using
      (CARTrace.boltzmann_summable (half_pos hβ) hd hm : Summable (CARTrace.boltzmann (β/2) d m))
  exact { T with
    index := FreeOccupation
    countable := inferInstance
    basis := comparisonBasis
    energy := E
    eigen := occupation_ket_eigen T
    gibbs := freeOccupationEquiv.summable_iff.mp hs }

/-- The spectral heat in the canonical free basis is exactly the
coordinate multiplier used by the ordered CAR calculation. -/
theorem occupation_free_heat (T : OccupationDynamics d m β
      (0 : Interaction.domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β) {s : ℝ} (hs : 0≤s) :
    occupationHeat (occupationInFreeBasis T hd hm hβ) s = CARTrace.freeHeat hs d m := by
  let U := occupationInFreeBasis T hd hm hβ
  let V := CARTrace.freeHeat hs d m
  have same (j : FreeOccupation) : occupationHeat U s (comparisonBasis j)=V (comparisonBasis j) := by
    have eig := spectralHeat_eigen U.basis U.energy U.cost_nonnegative U.energy_lower hs j
    change occupationHeat U s (comparisonBasis j) =
      (CARTrace.boltzmann s d m (freeOccupationEquiv.symm j):ℂ) • comparisonBasis j at eig
    rw [eig,comparison_basis_ket]
    apply lp.ext
    funext z
    simp only [V,CARTrace.freeHeat_apply]
    let w := freeOccupationEquiv.symm j
    change (CARTrace.boltzmann s d m w:ℂ)*CARTrace.ket w z =
      (CARTrace.boltzmann s d m z:ℂ)*CARTrace.ket w z
    classical
    by_cases h : z=w
    · rw [h]
    · simp [CARTrace.ket,lp.single_apply,h]
  apply ContinuousLinearMap.ext
  intro x
  have p := (occupationHeat U s).hasSum (comparisonBasis.hasSum_repr x)
  have q := V.hasSum (comparisonBasis.hasSum_repr x)
  simp only [map_smul,same] at p
  exact p.unique (by simpa only [map_smul] using q)

/-- The unit-shift free resolvent maps into the photon energy domain
with graph norm bounded by the original Hilbert norm. -/
theorem occupation_resolvent_graph_norm (d m : ℝ) (v : MatterOccupation) :
    Interaction.graphSize d (freeResolventToPhotonDomain d m (a:=1) one_pos v:MatterOccupation)≤‖v‖ := by
  have g := photon_graph_weight_bound (d:=d) (m:=m) (a:=1) one_pos le_rfl v
  have h := (shifted_diagonal_form (physicalFreeEnergy d m) (physical_nonnegative d m) (a:=1) one_pos v).2.2.2
  apply g.trans
  exact (sqrt_le_sqrt h).trans_eq (by rw [inv_one,one_mul,sqrt_sq (norm_nonneg _)])

/-- Positive-time free heat factors through the unit-shift resolvent by
a bounded coordinate multiplier on the complete occupation space. -/
theorem occupation_heat_resolvent_factor (T : OccupationDynamics d m β
      (0 : Interaction.domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β) {s : ℝ} (hs : 0<s) :
    ∃ D : Op MatterOccupation, ‖D‖≤1+s⁻¹ ∧ ∀ v : MatterOccupation,
      (freeResolventToPhotonDomain d m (a:=1) one_pos (D v):MatterOccupation)=
        occupationHeat (occupationInFreeBasis T hd hm hβ) s v := by
  let E := physicalFreeEnergy d m
  let w (z : JointOccupation) := (1+E z)*exp (-s*E z)
  have wb (z : JointOccupation) : ‖(w z:ℂ)‖≤1+s⁻¹ := by
    have he := physical_nonnegative d m z
    have e0 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) he)
    have e1 : E z*exp (-s*E z)≤s⁻¹ := by
      rw [←one_div,le_div_iff₀ hs]
      have h := mul_le_mul_of_nonneg_right (show s*E z≤exp (s*E z) by linarith [add_one_le_exp (s*E z)])
        (exp_pos (-s*E z)).le
      rw [←exp_add,show s*E z+-s*E z=0 by ring,exp_zero] at h
      linarith only [h,show E z*exp (-s*E z)*s=s*E z*exp (-s*E z) by ring]
    rw [Complex.norm_real,Real.norm_of_nonneg (by dsimp [w]; positivity)]
    unfold w
    rw [add_mul,one_mul]
    exact add_le_add e0 e1
  let D := occupationDiagonal (fun z => (w z:ℂ)) (by positivity : 0≤1+s⁻¹) wb
  refine ⟨D,occupationDiagonal_norm _ _ wb,?_⟩
  intro v
  rw [occupation_free_heat T hd hm hβ hs.le]
  apply lp.ext
  funext z
  change physicalFreeResolvent d m (a := 1) one_pos (D v) z = CARTrace.freeHeat hs.le d m v z
  rw [shiftedDiagonal_apply,occupationDiagonal_apply,CARTrace.freeHeat_apply]
  change (((1+E z)⁻¹:ℝ):ℂ)*((w z:ℂ)*v z)=(exp (-s*E z):ℂ)*v z
  have hn : 1+E z ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (physical_nonnegative d m z)).ne'
  rw [←mul_assoc,←Complex.ofReal_mul,show (1+E z)⁻¹*w z=exp (-s*E z) by
    dsimp only [w]; rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]]

set_option maxHeartbeats 550000 in
/-- The bounded regularized factor is the physical interaction applied
after the free heat, on every vector of the full occupation space. -/
theorem occupation_free_insertion (T : OccupationDynamics d m β
      (0 : Interaction.domain d →ₗ[ℂ] MatterOccupation))
    (hd : 0<d) (hm : 0<m) (hβ : 0<β)
    (W : Interaction.domain d →ₗ[ℂ] MatterOccupation) {C : ℝ} (hC : 0≤C)
    (bound : ∀ x, ‖W x‖≤C*Interaction.graphSize d (x:MatterOccupation))
    (K : Op MatterOccupation)
    (cols : let U := occupationInFreeBasis T hd hm hβ
      ∀ j, K (U.basis j)=((sqrt (1+(U.energy j+U.cost)))⁻¹:ℝ) •
        W ⟨U.basis j,U.photon (U.eigen j).choose⟩)
    {s : ℝ} (hs : 0<s) (x : MatterOccupation) :
    let U := occupationInFreeBasis T hd hm hβ
    ∃ h : occupationHeat U s x ∈ Interaction.domain d,
      K (occupationGraphHeat U s x)=W ⟨occupationHeat U s x,h⟩ := by
  let U := occupationInFreeBasis T hd hm hβ
  obtain ⟨D,_,domainHeat⟩ := occupation_heat_resolvent_factor T hd hm hβ hs
  let R := freeResolventToPhotonDomain d m (a := 1) one_pos
  let L := (W.comp R).mkContinuous C (fun v =>
    (bound (R v)).trans (mul_le_mul_of_nonneg_left (occupation_resolvent_graph_norm d m v) hC))
  let F := K.comp (occupationGraphHeat U s)
  let G := L.comp D
  have col (j : U.index) : K (U.basis j)=((sqrt (1+(U.energy j+U.cost)))⁻¹:ℝ) •
      W ⟨U.basis j,U.photon (U.eigen j).choose⟩ := cols j
  have same (j : FreeOccupation) : F (U.basis j)=G (U.basis j) := by
    have eig := spectralHeat_eigen U.basis U.energy U.cost_nonnegative U.energy_lower hs.le j
    have rwDomain : R (D (U.basis j)) =
        (exp (-s*U.energy j):ℂ) • (⟨U.basis j,U.photon (U.eigen j).choose⟩ : Interaction.domain d) := by
      apply Subtype.ext
      exact (domainHeat (U.basis j)).trans eig
    have hg : G (U.basis j) = (exp (-s*U.energy j):ℂ) •
        W ⟨U.basis j,U.photon (U.eigen j).choose⟩ := by
      change W (R (D (U.basis j))) = _
      rw [rwDomain,map_smul]
    change K (graphSpectralHeat U.basis U.energy U.cost s (U.basis j))=G (U.basis j)
    rw [hg,graphSpectralHeat_eigen U.basis U.energy U.cost_nonnegative U.energy_lower hs,
      K.map_smul,col j,←Complex.coe_smul,smul_smul]
    congr 1
    have hn : sqrt (1+(U.energy j+U.cost))≠0 :=
      (sqrt_pos.mpr (by linarith [U.energy_lower j])).ne'
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn]
  have eq : F x=G x := by
    have f := F.hasSum (U.basis.hasSum_repr x)
    have g := G.hasSum (U.basis.hasSum_repr x)
    simp only [map_smul,same] at f
    exact f.unique (by simpa only [map_smul] using g)
  refine ⟨domainHeat x ▸ (R (D x)).property,eq.trans ?_⟩
  change W (R (D x)) = _
  congr 1
  exact Subtype.ext (domainHeat x)

/-- This is the same whole occupation diagonal used in the finite-time
Wick calculation, with its physical charged and photon labels. -/
theorem free_basis_diagonal (A : Op MatterOccupation) :
    diagonalTrace comparisonBasis A = ∑' z : JointOccupation, (A (CARTrace.ket z)) z := by
  rw [diagonalTrace,←freeOccupationEquiv.tsum_eq
    (fun i => ⟪comparisonBasis i,A (comparisonBasis i)⟫)]
  apply tsum_congr
  intro z
  rw [comparison_basis_coordinate,comparison_basis_ket,Equiv.symm_apply_apply]

end UV.ThermalPair.Smeared
