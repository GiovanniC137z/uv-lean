import UV.ThermalPairWeakCanonical
import UV.ThermalPairCARMatrix
import UV.ThermalPairNoncommuting
import UV.ThermalPairOccupationVacuum
import UV.ThermalPairInteractionPairProjection
import UV.ThermalPairProjectedRealization

/-! Sharp vacuum and pair probes of the projected positive-width
fermionic current on the actual finite-box occupation Hilbert space. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real UV.SectorPlane ContinuousLinearMap MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace

private noncomputable local instance : LinearOrder PairFermionMode :=
  let embedding := Countable.exists_injective_nat PairFermionMode
  LinearOrder.lift' embedding.choose embedding.choose_spec

/-- Empty matter and empty photon state. -/
def emptyKet : MatterOccupation := lp.single 2 (∅,0) 1

/-- The oriented two-fermion probe. The creation order matches that
of the positive-frequency piece of the current. -/
def sharpPair (s t : Fin 2) (p q : OrderedHopWinding) : MatterOccupation :=
  (torusMode (s.castAdd 2) p).adjoint ((torusMode (Fin.natAdd 2 t) q).adjoint emptyKet)

private theorem sharp_vac (a : Fin 4) (k : OrderedHopWinding) : torusMode a k emptyKet=0 := by
  apply lp.ext
  funext ⟨S,n⟩
  change annihilator (a,k) emptyKet (S,n)=0
  rw [annihilator_apply]
  by_cases h : (a,k)∈S
  · simp [h]
  · simp [Occupation.toggle,h,emptyKet,lp.single_apply]

private theorem sharp_exchange (a b : Fin 4) (p q : OrderedHopWinding) (z : MatterOccupation) :
    torusMode a p ((torusMode b q).adjoint z)=
      (if (a,p)=(b,q) then z else 0) - (torusMode b q).adjoint (torusMode a p z) := by
  have eq := congrArg (fun T : EndOp => T z)
    (occupation_mixed (K:=PairFermionMode) (Γ:=MaxwellMode →₀ ℕ) (b,q) (a,p))
  simp only [star_eq_adjoint,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply] at eq
  apply eq_sub_of_add_eq'
  change _+_ = if (a,p)=(b,q) then z else 0
  change (torusMode b q).adjoint (torusMode a p z) + torusMode a p ((torusMode b q).adjoint z) = _ at eq
  rw [eq]
  by_cases h : (a,p)=(b,q)
  · rw [if_pos h.symm,if_pos h]; rfl
  · rw [if_neg (Ne.symm h),if_neg h]; rfl

set_option maxHeartbeats 900000 in
private theorem heat_hasSum {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    (a : Fin 4) (x : ChargeSpatialMomentum) (z : MatterOccupation) :
    HasSum (fun k => heatCoefficient d V κ r x k • torusMode a k z)
      (torusField a d V κ r x z) := by
  obtain ⟨_,_,budget⟩ := ordered_torus_gaussian_shift (δ := fun _ => d) (fun _ => hd) (a:=2*κ*r) (by linarith)
  have hs := (budget 1 (by norm_num) le_rfl 0).1
  simp only [mul_one,add_zero] at hs
  have hf := smear_summable (torus_mode_car a) (f:=heatCoefficient d V κ r x)
    (by simpa only [heatCoefficient_square hV] using hs.div_const V)
  have val := (ContinuousLinearMap.apply ℂ MatterOccupation z).hasSum hf.hasSum
  simpa only [apply_apply,smul_apply,torusField,field] using val

private theorem field_vac {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    (a : Fin 4) (x : ChargeSpatialMomentum) : torusField a d V κ r x emptyKet=0 := by
  exact (heat_hasSum hd hV hr a x emptyKet).unique (by simpa only [sharp_vac,smul_zero] using (hasSum_zero (β:=OrderedHopWinding) (α:=MatterOccupation)))

private theorem field_single_particle {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    (a b : Fin 4) (q : OrderedHopWinding) (x : ChargeSpatialMomentum) :
    torusField a d V κ r x ((torusMode b q).adjoint emptyKet)=
      if a=b then heatCoefficient d V κ r x q • emptyKet else 0 := by
  apply (heat_hasSum hd hV hr ..).unique
  by_cases h : a=b
  · subst b
    rw [if_pos rfl]
    apply (hasSum_ite_eq q (heatCoefficient d V κ r x q • emptyKet)).congr_fun
    intro k
    by_cases hk : k=q
    · subst k; simp [sharp_exchange,sharp_vac]
    · simp [sharp_exchange,sharp_vac,hk]
  · simp [sharp_exchange,sharp_vac,h,hasSum_zero]

set_option maxHeartbeats 800000 in
private theorem low_field_pair {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    (a s t : Fin 2) (p q : OrderedHopWinding) (x : ChargeSpatialMomentum) :
    torusField (a.castAdd 2) d V κ r x (sharpPair s t p q)=
      if a=s then heatCoefficient d V κ r x p • (torusMode (Fin.natAdd 2 t) q).adjoint emptyKet else 0 := by
  have sep : a.castAdd 2≠t.addNat 2 := by fin_cases a <;> fin_cases t <;> decide
  apply (heat_hasSum hd hV hr ..).unique
  by_cases h : a=s
  · subst s
    rw [if_pos rfl]
    apply (hasSum_ite_eq p (heatCoefficient d V κ r x p • (torusMode (Fin.natAdd 2 t) q).adjoint emptyKet)).congr_fun
    intro k
    by_cases hk : k=p
    · subst k; simp [sharpPair,sharp_exchange,sep,sharp_vac]
    · simp [sharpPair,sharp_exchange,sep,sharp_vac,hk]
  · have diff : a.castAdd 2≠s.castAdd 2 := fun e => h (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) e))
    simp [sharpPair,sharp_exchange,diff,sep,sharp_vac,h,hasSum_zero]

theorem emptyKet_support (z : JointOccupation) (hz : emptyKet z≠0) : z=(∅,0) := by
  by_contra h
  exact hz (lp.single_apply_ne 2 _ _ h)

private theorem sharp_create_support (a : Fin 4) (k : OrderedHopWinding) (z : MatterOccupation)
    (S : Finset PairFermionMode) (fresh : (a,k)∉S)
    (support : ∀ i, z i≠0 → i=(S,0)) (i : JointOccupation)
    (hi : ((torusMode a k).adjoint z) i≠0) : i=(insert (a,k) S,0) := by
  obtain ⟨R,n⟩ := i
  change (annihilator (a,k)).adjoint z (R,n)≠0 at hi
  rw [occupation_adjoint,creator_apply] at hi
  have he := support _ (right_ne_zero_of_mul hi)
  have ee := Prod.ext_iff.mp he
  refine Prod.ext ?_ ee.2
  change R=insert (a,k) S
  have e : Occupation.toggle (a,k) R = S := ee.1
  rw [←Occupation.toggle_self (a,k) R,e,Occupation.toggle,if_neg fresh]
  ext i; simp

/-- Support is the single, zero-photon joint label with both occupied
species; the unspecified enumeration of fermions affects only its sign. -/
theorem sharpPair_support (s t : Fin 2) (p q : OrderedHopWinding) (z : JointOccupation)
    (hz : sharpPair s t p q z≠0) : z=({(s.castAdd 2,p),(Fin.natAdd 2 t,q)},0) := by
  have sep : s.castAdd 2≠t.addNat 2 := by fin_cases s <;> fin_cases t <;> decide
  apply sharp_create_support (s.castAdd 2) p _ {(Fin.natAdd 2 t,q)} (by simp [sep]) _ z hz
  simpa using sharp_create_support (Fin.natAdd 2 t) q emptyKet ∅ (by simp) emptyKet_support

private theorem empty_norm : ⟪emptyKet,emptyKet⟫=1 := by
  simp [emptyKet,lp.inner_single_left]

private theorem pair_double_inner {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    (s t : Fin 2) (p q : OrderedHopWinding) (x : ChargeSpatialMomentum) (a b : Fin 2) :
    ⟪torusField (Fin.natAdd 2 b) d V κ r x
       (torusField (a.castAdd 2) d V κ r x (sharpPair s t p q)),emptyKet⟫ =
        if a=s ∧ b=t then conj (heatCoefficient d V κ r x p*heatCoefficient d V κ r x q) else 0 := by
  rw [low_field_pair hd hV hr]
  by_cases ha : a=s <;> by_cases hb : b=t
  · subst a; subst b
    simp [field_single_particle hd hV hr,inner_smul_left,empty_norm]
  · have diff : b.addNat 2≠t.addNat 2 := by
      intro h; apply hb; apply Fin.ext; have eq := congrArg Fin.val h; simpa using eq
    simp [ha,hb,field_single_particle hd hV hr,diff]
  · simp [ha]
  · simp [ha]

/-- The full Hermitian current has exactly the ordered two-creation
vacuum-to-pair coefficient, including both conjugated heat waves. -/
theorem sharp_pair_current {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    (s t : Fin 2) (p q : OrderedHopWinding) (x : ChargeSpatialMomentum)
    (u : UnitVector ChargeSpatialMomentum) :
    ⟪sharpPair s t p q,current d V κ r x u emptyKet⟫ =
      spinPair u s t * conj (heatCoefficient d V κ r x p*heatCoefficient d V κ r x q) := by
  exact hermitian_pair_creation_matrix u (fun s => torusField (s.castAdd 2) d V κ r x)
    (fun t => torusField (Fin.natAdd 2 t) d V κ r x) (sharpPair s t p q) emptyKet s t _
    (fun a => field_vac hd hV hr (a.castAdd 2) x) (pair_double_inner hd hV hr s t p q x)

/-- The Bochner-projected current matrix on the actual Fock states. -/
theorem sharp_pair_projection {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {d V κ r : ℝ} (hd : 0<d) (hV : 0<V) (hr : 0<κ*r)
    (s t : Fin 2) (p q : OrderedHopWinding)
    (pos : X → ChargeSpatialMomentum) (u : X → UnitVector ChargeSpatialMomentum)
    (hp : Measurable pos) (hu : Measurable u) (v : Lp ℂ 2 μ) :
    ⟪sharpPair s t p q,projection d V κ r pos u v emptyKet⟫ =
      ∫ x, conj (v x)*(spinPair (u x) s t*conj (heatCoefficient d V κ r (pos x) p*
        heatCoefficient d V κ r (pos x) q)) ∂μ := by
  let K := (innerSL ℂ (sharpPair s t p q)).comp (ContinuousLinearMap.apply ℂ MatterOccupation emptyKet)
  change K (∫ x, conj (v x) • current d V κ r (pos x) (u x) ∂μ)=_
  rw [←K.integral_comp_comm (integral_projection hd hV hr hp hu v)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change ⟪sharpPair s t p q,conj (v x) • current d V κ r (pos x) (u x) emptyKet⟫=_
  rw [inner_smul_right,sharp_pair_current hd hV hr]

/-- Every nonzero real standing mode admits an explicit sharp pair with
nonvanishing transition from the free vacuum for its projected current. -/
theorem standing_current_witness {L κ r : ℝ} (hL : 0<L) (hr : 0<κ*r) (j : MaxwellMode) :
    let d := 2*π/L
    let hd : 0<d := div_pos (mul_pos (by norm_num) pi_pos) hL
    ∃ s t : Fin 2, ⟪sharpPair s t 0 j.2.val,
      projection d (L^3) κ r (Cube.position L) Cube.direction (Cube.standingMode hd L j) emptyKet⟫≠0 := by
  intro d hd
  obtain ⟨s,t,nonzero⟩ := Cube.standing_heat_pair_nonzero hL κ r j
  refine ⟨s,t,?_⟩
  rw [sharp_pair_projection hd (pow_pos hL 3) hr s t 0 j.2.val _ _ (Cube.position_measurable L) Cube.direction_measurable]
  exact nonzero

/-- In the complete interacting eigenbasis, every real standing current
has a nonzero matrix element across a strictly positive energy gap.
The hypotheses are the actual Hamiltonian range-action formula and
its eigendata. No noncommutation or pair-overlap premise is required. -/
theorem standing_upward_witness {ι : Type*} {L m κ r a : ℝ}
    (hL : 0<L) (hm : 0<m) (hκ : 0<κ) (hr : 0<r) (ha : 0<a) (g : ℝ)
    (D : Submodule ℂ MatterOccupation) (H : D →ₗ[ℂ] MatterOccupation)
    (symmetric : ∀ x y : D, ⟪H x,(y:MatterOccupation)⟫=⟪(x:MatterOccupation),H y⟫)
    (b : HilbertBasis ι ℂ MatterOccupation) (E : ι → ℝ)
    (eig : ∀ i, ∃ hi : b i∈D, H ⟨b i,hi⟩=(E i:ℂ) • b i) (i : MaxwellMode) :
    let d := 2*π/L
    let hd : 0<d := div_pos (mul_pos (by norm_num) pi_pos) hL
    let v := Cube.standingMode hd L
    let J := fun j => projection d (L^3) κ r (Cube.position L) Cube.direction (v j)
    let W := projectedInteraction hd (pow_pos hL 3) hκ hr g (Cube.position L) Cube.direction v
      (Cube.standing_modes_orthonormal hd hL)
    (∀ z : MatterOccupation, ∃ hz : physicalFreeResolvent d m ha z∈D,
      H ⟨physicalFreeResolvent d m ha z,hz⟩ =
        z-(a:ℂ) • physicalFreeResolvent d m ha z+W (freeResolventToPhotonDomain d m ha z)) →
    ∃ ij : Upward E, ⟪b ij.val.1,J i (b ij.val.2)⟫≠0 := by
  intro d hd v J W action
  have hV := pow_pos hL 3
  have ht := mul_pos hκ hr
  have fiber (j : MaxwellMode) : Fiber (J j) :=
    (projection_fibers hd hV ht (Cube.position_measurable L) Cube.direction_measurable (v j)).1
  let M := projectedInteractionBound (μ:=Cube.measure L) d (L^3) κ r
  have hM : 0≤M := projectedInteractionBound_nonnegative d (L^3) κ r
  have bounded (j : MaxwellMode) : ‖J j‖≤M :=
    projection_norm hd hV ht (v j) ((Cube.standing_modes_orthonormal hd hL).norm_eq_one j)
  have symJ : IsSelfAdjoint (J i) := real_projection_selfAdjoint d (L^3) κ r _ _ (v i)
    (Cube.standing_mode_real hd L i)
  obtain ⟨s,t,wit⟩ := standing_current_witness hL ht i
  let P := sharpPair s t 0 i.2.val
  have hPV : VacuumSupport P := by
    intro S n hn
    by_contra h
    exact hn (congrArg Prod.snd (sharpPair_support s t 0 i.2.val (S,n) h))
  have hEV : VacuumSupport emptyKet := vacuum_singleton _ _
  let x : domain d := ⟨P,vacuum_support_finite hPV d⟩
  let y : domain d := ⟨emptyKet,vacuum_support_finite hEV d⟩
  let e := physicalFreeEnergy d m ({(s.castAdd 2,0),(Fin.natAdd 2 t,i.2.val)},0)
  obtain ⟨hx,actX⟩ := realized_free_eigen_action ha D H W action x e (fun z hz =>
    congrArg (physicalFreeEnergy d m) (sharpPair_support s t 0 i.2.val z hz))
  obtain ⟨hy,actY⟩ := realized_free_eigen_action ha D H W action y 0 (fun z hz => by
    rw [emptyKet_support z hz,physicalFreeEnergy_empty])
  have ep : 0<e := physicalFreeEnergy_pair_pos d hm s t 0 i.2.val
  apply upward_of_commutator_form D H symmetric b E (fun j => (eig j).choose)
    (fun j => (eig j).choose_spec) (J i) symJ.isSymmetric ⟨_,hx⟩ ⟨_,hy⟩
  rw [occupation_vacuum_commutator hd hr g J hM bounded fiber (J i) (fiber i)
    x y hPV hEV _ _ e 0 actX actY,sub_zero]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ep.ne') wit

end UV.ThermalPair.Smeared.Interaction
