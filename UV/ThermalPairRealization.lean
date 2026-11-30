import UV.ThermalPairFreeEnergy
import UV.ThermalFreeFormResolvent
import UV.ThermalCompactSpectrumGibbs

/-! Closure and thermal spectrum of the relative magnetic perturbation on
the untruncated torus occupation space. -/
noncomputable section
namespace UV.ThermalPair.Smeared
open Real UV.SectorPlane
open scoped ComplexInnerProductSpace Topology

abbrev physicalFreeResolvent (d m : ℝ) {a : ℝ} (ha : 0<a) :=
  shiftedDiagonal (physicalFreeEnergy d m) (physical_nonnegative d m) ha

/-- Every vector in the range of the free resolvent has finite photon energy. -/
theorem free_resolvent_photon_domain (d m : ℝ) {a : ℝ} (ha : 0<a) (x : MatterOccupation) :
    physicalFreeResolvent d m ha x ∈ Interaction.domain d := by
  have s := (shifted_diagonal_unshifted_form (physicalFreeEnergy d m) (physical_nonnegative d m) ha x).1
  exact s.of_nonneg_of_le (fun z => mul_nonneg (Interaction.photonEnergy_nonnegative d z) (sq_nonneg _))
    (fun z => mul_le_mul_of_nonneg_right (photon_le_physical d m z) (sq_nonneg _))

def freeResolventToPhotonDomain (d m : ℝ) {a : ℝ} (ha : 0<a) : MatterOccupation →ₗ[ℂ] Interaction.domain d :=
  (physicalFreeResolvent d m ha).toLinearMap.codRestrict _ (free_resolvent_photon_domain d m ha)

theorem photon_graph_weight_bound {d m a : ℝ} (ha : 0<a) (ha1 : 1≤a) (x : MatterOccupation) :
    Interaction.graphSize d (physicalFreeResolvent d m ha x) ≤ sqrt ((⟪physicalFreeResolvent d m ha x,x⟫).re) := by
  let v := physicalFreeResolvent d m ha x
  have s := shifted_diagonal_form (physicalFreeEnergy d m) (physical_nonnegative d m) ha x
  have sg := Interaction.graph_weight d v (free_resolvent_photon_domain d m ha x)
  have nonneg : 0≤Interaction.graphSize d v := sqrt_nonneg _
  apply (le_sqrt nonneg ((mul_nonneg ha.le (sq_nonneg ‖v‖)).trans s.2.2.1)).2
  rw [←sg.tsum_eq,←s.2.1]
  exact sg.summable.tsum_le_tsum
    (fun z => mul_le_mul_of_nonneg_right (add_le_add ha1 (photon_le_physical d m z)) (sq_nonneg _))
    s.1

/-- Any symmetric magnetic interaction with the proved photon graph
bound gives a self-adjoint Hamiltonian on the exact unshifted free
operator domain, a complete Gibbs spectrum, and finite half-temperature
traces for every positive inverse temperature. -/
theorem realize_occupation_hamiltonian {d m : ℝ} (hd : 0<d) (hm : 0<m)
    (W : Interaction.domain d →ₗ[ℂ] MatterOccupation) {C : ℝ} (hC : 0≤C)
    (hw : ∀ ψ, ‖W ψ‖ ≤ C*Interaction.graphSize d (ψ:MatterOccupation))
    (ws : ∀ (ψ φ : Interaction.domain d), ⟪W ψ,(φ:MatterOccupation)⟫=⟪(ψ:MatterOccupation),W φ⟫) :
    ∃ (a : ℝ) (ha : 0<a) (R : MatterOccupation →L[ℂ] MatterOccupation) (hR : Function.Injective R),
      let H := thermalShiftedInverse R hR a
      1≤a ∧ IsSelfAdjoint H ∧ IsCompactOperator R ∧
      (∀ ψ : MatterOccupation, ψ ∈ H.domain ↔
        Memℓp (fun z => (physicalFreeEnergy d m z:ℂ)*ψ z) 2) ∧
      (∀ x : MatterOccupation, ∃ hx : physicalFreeResolvent d m ha x ∈ H.domain,
          H ⟨physicalFreeResolvent d m ha x,hx⟩ = x-(a:ℂ) • physicalFreeResolvent d m ha x+W (freeResolventToPhotonDomain d m ha x)) ∧
      (∀ ψ : H.domain, ∃ u : Finset JointOccupation → H.domain,
        (∀ s i, i∉s → (u s:MatterOccupation) i=0) ∧
        Filter.Tendsto (fun s => ((u s:MatterOccupation),H (u s))) Filter.atTop (𝓝 ((ψ:MatterOccupation),H ψ))) ∧
      (∃ cost : ℝ, 0≤cost ∧ ∀ ψ : H.domain,
        Summable (fun z => physicalFreeEnergy d m z*‖(ψ:MatterOccupation) z‖^2) ∧
        (∑' z,physicalFreeEnergy d m z*‖(ψ:MatterOccupation) z‖^2)/2 -
          cost*‖(ψ:MatterOccupation)‖^2 ≤ (⟪(ψ:MatterOccupation),H ψ⟫).re) ∧
      ∀ β : ℝ, 0<β →
      ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ MatterOccupation) (E : ι → ℝ),
        (∀ i, ∃ hi : b i ∈ H.domain, H ⟨b i,hi⟩=(E i:ℂ) • b i) ∧
        Summable (fun i => exp (-(β/2)*E i)) := by
  let a := max 1 ((C+1)^2)
  have ha1 : 1≤a := le_max_left ..
  have ha : 0<a := zero_lt_one.trans_le ha1
  have large : C<sqrt a := by
    apply (lt_sqrt hC).2
    exact (show C^2 < (C+1)^2 by nlinarith).trans_le (le_max_right ..)
  let D := physicalFreeResolvent d m ha
  let F := W.comp (freeResolventToPhotonDomain d m ha)
  have fbound (x : MatterOccupation) : ‖F x‖ ≤ C*sqrt ((⟪D x,x⟫).re) :=
    (hw _).trans (mul_le_mul_of_nonneg_left (photon_graph_weight_bound ha ha1 x) hC)
  have slope (x : MatterOccupation) : ‖F x‖ ≤ (C/sqrt a)*‖x‖ := by
    have up := (shifted_diagonal_form (physicalFreeEnergy d m) (physical_nonnegative d m) ha x).2.2.2
    have sq : sqrt (a⁻¹*‖x‖^2)=‖x‖/sqrt a := by
      rw [sqrt_mul (inv_nonneg.mpr ha.le),sqrt_inv,sqrt_sq (norm_nonneg _),div_eq_mul_inv,mul_comm]
    calc
      _ ≤ C*sqrt ((⟪D x,x⟫).re) := fbound x
      _ ≤ C*sqrt (a⁻¹*‖x‖^2) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt up) hC
      _ = _ := by rw [sq]; ring
  let B := F.mkContinuous (C/sqrt a) slope
  have sym (x y : MatterOccupation) : ⟪D x,y+B y⟫=⟪x+B x,D y⟫ := by
    rw [inner_add_right,inner_add_left]
    congr 1
    · exact shiftedDiagonal_symmetric _ _ ha x y
    · exact (ws (freeResolventToPhotonDomain d m ha x) (freeResolventToPhotonDomain d m ha y)).symm
  obtain ⟨bn,bp⟩ := free_relative_shift_bound (physicalFreeEnergy d m) (physical_nonnegative d m) ha hC large B fbound
  obtain ⟨R,hR,rs,rc,rp,hs,dom,he⟩ := compact_perturbed_inverse D B (shiftedDiagonal_injective _ _ ha)
    (shiftedDiagonal_compact _ _ ha (physical_finite_sublevel hd hm)) bn sym bp
  let H := thermalShiftedInverse R hR a
  have hD : H.domain = LinearMap.range D.toLinearMap := dom
  have eq (x : MatterOccupation) : ∃ hx : D x ∈ H.domain,
      H ⟨D x,hx⟩=x+B x-(a:ℂ) • D x := by
    obtain ⟨hx,e⟩ := he x
    refine ⟨hx,?_⟩
    change sourceRangeInverse R hR ⟨D x,hx⟩+(-(a:ℂ)) • D x=_
    rw [e,neg_smul,sub_eq_add_neg]
  refine ⟨a,ha,R,hR,ha1,thermal_shifted_selfAdjoint R hR rs a,rc,?_,?_,?_,?_,?_⟩
  · intro x
    rw [hD,shiftedDiagonal_range]
    have hm := (lp.memℓp x).const_smul (a:ℂ)
    constructor
    · intro h
      convert h.sub hm using 1
      funext z
      simp [Complex.ofReal_add]
      ring
    · intro h
      convert hm.add h using 1
      funext z
      simp [Complex.ofReal_add]
      ring
  · intro x
    obtain ⟨hx,e⟩ := eq x
    refine ⟨hx,e.trans ?_⟩
    change x+B x-(a:ℂ) • D x = x-(a:ℂ) • D x+B x
    abel
  · intro v
    exact occupation_graph_approximation (physicalFreeEnergy d m) (physical_nonnegative d m) ha B H hD eq v
  · refine ⟨(C^2+a)/2,by positivity,?_⟩
    intro ψ
    have haveRange : (ψ:MatterOccupation) ∈ LinearMap.range D.toLinearMap := hD ▸ ψ.property
    obtain ⟨x,ex⟩ := haveRange
    change D x=(ψ:MatterOccupation) at ex
    obtain ⟨hx,ee⟩ := eq x
    rw [show (⟨D x,hx⟩ : H.domain)=ψ from Subtype.ext ex] at ee
    have hs := (shifted_diagonal_unshifted_form (physicalFreeEnergy d m) (physical_nonnegative d m) ha x).1
    have lower := free_relative_unshifted_lower (physicalFreeEnergy d m) (physical_nonnegative d m) ha B x (fbound x)
    change (∑' z,physicalFreeEnergy d m z*‖D x z‖^2)/2-((C^2+a)/2)*‖D x‖^2 ≤ (⟪D x,x+B x-(a:ℂ) • D x⟫).re at lower
    rw [←ee,ex] at lower
    exact ⟨ex ▸ hs,lower⟩
  · intro β hβ
    apply compact_resolvent_gibbs_basis R hR rc rs rp a ((C^2+a)/2) comparisonBasis hd hm hβ
    intro ψ hψ
    have haveRange : (ψ:MatterOccupation) ∈ LinearMap.range D.toLinearMap := hD ▸ ψ.property
    obtain ⟨x,ex⟩ := haveRange
    change D x=(ψ:MatterOccupation) at ex
    obtain ⟨hx,ee⟩ := eq x
    have normone : ‖D x‖=1 := ex ▸ hψ
    have hs := (shifted_diagonal_unshifted_form (physicalFreeEnergy d m) (physical_nonnegative d m) ha x).1
    let q := fun z : JointOccupation => ‖comparisonBasis.repr (D x) (freeOccupationEquiv z)‖^2 *
      freeEnergy d m (freeOccupationEquiv z)
    have entry (z : JointOccupation) : q z ≤ physicalFreeEnergy d m z*‖D x z‖^2 := by
      dsimp [q]
      rw [HilbertBasis.repr_apply_apply,comparison_basis_coordinate,mul_comm]
      exact mul_le_mul_of_nonneg_right (reference_le_physical d m z) (sq_nonneg _)
    have sq := hs.of_nonneg_of_le
      (fun z => mul_nonneg (sq_nonneg _) (free_energy_nonnegative d m (freeOccupationEquiv z))) entry
    have bound := sq.tsum_le_tsum entry hs
    rw [show (⟨D x,hx⟩ : H.domain)=ψ from Subtype.ext ex] at ee
    have lower := free_relative_unshifted_lower (physicalFreeEnergy d m) (physical_nonnegative d m) ha B x (fbound x)
    change (∑' z,physicalFreeEnergy d m z*‖D x z‖^2)/2-((C^2+a)/2)*‖D x‖^2 ≤ (⟪D x,x+B x-(a:ℂ) • D x⟫).re at lower
    rw [←ee,normone,one_pow,mul_one] at lower
    refine ⟨?_,?_⟩
    · rw [←ex]
      apply freeOccupationEquiv.summable_iff.mp
      exact sq.congr (fun z => by rw [HilbertBasis.repr_apply_apply]; rfl)
    · have qsum : (∑' j, ‖⟪comparisonBasis j,(ψ:MatterOccupation)⟫‖^2*freeEnergy d m j) = ∑' z,q z := by
        rw [←ex,←freeOccupationEquiv.tsum_eq (fun j => ‖⟪comparisonBasis j,D x⟫‖^2*freeEnergy d m j)]
        exact tsum_congr fun z => by rw [←HilbertBasis.repr_apply_apply]
      rw [qsum]
      have leq := sub_le_sub_right (div_le_div_of_nonneg_right bound (by norm_num : (0:ℝ)≤2)) ((C^2+a)/2)
      have cmp := leq.trans lower
      rwa [ex] at cmp

end UV.ThermalPair.Smeared
