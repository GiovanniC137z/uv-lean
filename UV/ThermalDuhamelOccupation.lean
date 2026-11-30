import UV.ThermalDuhamelBochner
import UV.ThermalPairRealization

/-! Duhamel's formula for two actual symmetric occupation Hamiltonians at
the same box and mass. The common kinetic domain and its lower form pay
for the interaction difference in the complete Gibbs eigenbases. -/
noncomputable section
namespace UV.ThermalPair.Smeared
open Real Set Duhamel
open scoped ComplexInnerProductSpace

/-- Fixed-box occupation Hamiltonian, including its full action and the
Gibbs spectrum obtained from the compact perturbed resolvent. -/
structure OccupationDynamics (d m β : ℝ) (W : Interaction.domain d →ₗ[ℂ] MatterOccupation) where
  H : MatterOccupation →ₗ.[ℂ] MatterOccupation
  self : IsSelfAdjoint H
  compactResolvent : ∃ (a : ℝ) (R : MatterOccupation →L[ℂ] MatterOccupation) (hi : Function.Injective R),
    0<a ∧ IsCompactOperator R ∧ H=thermalShiftedInverse R hi a
  domain : ∀ x : MatterOccupation, x∈H.domain ↔ Memℓp (fun z => (physicalFreeEnergy d m z:ℂ)*x z) 2
  photon : H.domain ≤ Interaction.domain d
  coordinate : ∀ (x : H.domain) z, (H x) z =
    (physicalFreeEnergy d m z:ℂ)*(x:MatterOccupation) z+(W ((Submodule.inclusion photon) x)) z
  cost : ℝ
  cost_nonnegative : 0≤cost
  lower : ∀ x : H.domain, Summable (fun z => physicalFreeEnergy d m z*‖(x:MatterOccupation) z‖^2) ∧
    (∑' z, physicalFreeEnergy d m z*‖(x:MatterOccupation) z‖^2)/2-cost*‖x‖^2 ≤ (⟪(x:MatterOccupation),H x⟫).re
  index : Type
  countable : Countable index
  basis : HilbertBasis index ℂ MatterOccupation
  energy : index → ℝ
  eigen : ∀ i, ∃ h : basis i∈H.domain, H ⟨basis i,h⟩=(energy i:ℂ) • basis i
  gibbs : Summable (fun i => exp (-(β/2)*energy i))

theorem occupationDynamics_exists {d m β C : ℝ} (hd : 0<d) (hm : 0<m) (hβ : 0<β)
    (W : Interaction.domain d →ₗ[ℂ] MatterOccupation) (hC : 0≤C)
    (bound : ∀ x, ‖W x‖ ≤ C*Interaction.graphSize d (x:MatterOccupation))
    (symm : ∀ x y : Interaction.domain d, ⟪W x,(y:MatterOccupation)⟫=⟪(x:MatterOccupation),W y⟫) :
    Nonempty (OccupationDynamics d m β W) := by
  obtain ⟨a,ha,R,hi,_,self,compact,dom,eqn,_,⟨cost,hc,lower⟩,spec⟩ :=
    realize_occupation_hamiltonian hd hm W hC bound symm
  obtain ⟨ι,ci,b,E,eig,gibbs⟩ := spec β hβ
  let H := thermalShiftedInverse R hi a
  let f := physicalFreeEnergy d m
  have image (x : H.domain) : ∃ y : MatterOccupation,
      (∀ z, y z=((a+f z:ℝ):ℂ)*(x:MatterOccupation) z) ∧ physicalFreeResolvent d m ha y=(x:MatterOccupation) := by
    have hx := (dom x).1 x.property
    have c := ((lp.memℓp (x:MatterOccupation)).const_smul (a:ℂ)).add hx
    have mem : Memℓp (fun z => ((a+f z:ℝ):ℂ)*(x:MatterOccupation) z) 2 := by
      convert c using 1
      funext z; change ((a+f z:ℝ):ℂ)*_=(a:ℂ)*_+(f z:ℂ)*_
      push_cast; ring
    let y : MatterOccupation := ⟨_,mem⟩
    refine ⟨y,fun _ => rfl,?_⟩
    ext z
    rw [physicalFreeResolvent,shiftedDiagonal_apply]
    change (((a+f z)⁻¹:ℝ):ℂ)*(((a+f z:ℝ):ℂ)*(x:MatterOccupation) z)=_
    have nz : a+f z ≠ 0 := (add_pos_of_pos_of_nonneg ha (physical_nonnegative d m z)).ne'
    rw [←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ nz,Complex.ofReal_one,one_mul]
  have phot : H.domain ≤ Interaction.domain d := by
    intro x hx
    obtain ⟨y,_,eq⟩ := image ⟨x,hx⟩
    change physicalFreeResolvent d m ha y=x at eq
    rw [←eq]
    exact free_resolvent_photon_domain d m ha y
  refine ⟨⟨H,self,⟨a,R,hi,ha,compact,rfl⟩,dom,phot,?_,cost,hc,lower,ι,ci,b,E,eig,gibbs⟩⟩
  intro x z
  obtain ⟨y,xy,eq⟩ := image x
  obtain ⟨hy,h⟩ := eqn y
  rw [show (⟨physicalFreeResolvent d m ha y,hy⟩ : H.domain)=x from Subtype.ext eq] at h
  have p : freeResolventToPhotonDomain d m ha y=(Submodule.inclusion phot) x := Subtype.ext eq
  rw [p,eq] at h
  have q := congrArg (fun v : MatterOccupation => v z) h
  change (H x) z=(y z-(a:ℂ)*(x:MatterOccupation) z)+(W ((Submodule.inclusion phot) x)) z at q
  rw [q,xy]; dsimp [f]; push_cast; ring

variable {d m β : ℝ} {W V : Interaction.domain d →ₗ[ℂ] MatterOccupation}

private def OccupationDynamics.vector (S : OccupationDynamics d m β W) (i : S.index) : S.H.domain :=
  ⟨S.basis i,(S.eigen i).choose⟩

theorem OccupationDynamics.energy_lower (S : OccupationDynamics d m β W) (i : S.index) :
    0≤S.energy i+S.cost := by
  let v := S.vector i
  have h := (S.lower v).2
  have nv : ‖v‖=1 := S.basis.orthonormal.norm_eq_one i
  have ev : S.H v=(S.energy i:ℂ) • (v:MatterOccupation) := (S.eigen i).choose_spec
  have sv : (⟪(v:MatterOccupation),v⟫).re=1 := by
    rw [show (⟪(v:MatterOccupation),(v:MatterOccupation)⟫).re=‖v‖^2 from
      (norm_sq_eq_re_inner (𝕜:=ℂ) (v:MatterOccupation)).symm,nv,one_pow]
  rw [ev,inner_smul_right,Complex.re_ofReal_mul,sv,mul_one,nv,one_pow,mul_one] at h
  have n : 0≤∑' z,physicalFreeEnergy d m z*‖(v:MatterOccupation) z‖^2 := tsum_nonneg (fun z => mul_nonneg (physical_nonnegative d m z)
    (sq_nonneg ‖(v:MatterOccupation) z‖))
  linarith

/-- Two realizations at the same kinetic energy have the same exact
operator domain, even when the compact-resolvent shifts differ. -/
theorem OccupationDynamics.same_domain (S : OccupationDynamics d m β W) (T : OccupationDynamics d m β V) :
    S.H.domain=T.H.domain := by ext x; rw [S.domain,T.domain]

private theorem OccupationDynamics.graph_dominated (S : OccupationDynamics d m β W) (x : S.H.domain) :
    Interaction.graphSize d (x:MatterOccupation)^2 ≤
      2*((⟪(x:MatterOccupation),S.H x⟫).re+(1+S.cost)*‖x‖^2) := by
  have hs := S.lower x
  have nn (z) : 0≤photonEnergy d z*‖(x:MatterOccupation) z‖^2 :=
    mul_nonneg (Interaction.photonEnergy_nonnegative d z) (sq_nonneg _)
  have e (z) : photonEnergy d z*‖(x:MatterOccupation) z‖^2 ≤ physicalFreeEnergy d m z*‖(x:MatterOccupation) z‖^2 :=
    mul_le_mul_of_nonneg_right (photon_le_physical d m z) (sq_nonneg _)
  have pay := (hs.1.of_nonneg_of_le nn e).tsum_le_tsum e hs.1
  rw [Interaction.graphSize,sq_sqrt (add_nonneg (tsum_nonneg nn) (sq_nonneg _))]
  change (∑' z, photonEnergy d z*‖(x:MatterOccupation) z‖^2)+‖x‖^2 ≤ _
  nlinarith only [pay,hs.2,sq_nonneg ‖x‖]

def domainDifference (S : OccupationDynamics d m β V) (W : Interaction.domain d →ₗ[ℂ] MatterOccupation) :
    S.H.domain →ₗ[ℂ] MatterOccupation := (W-V).comp (Submodule.inclusion S.photon)

private theorem difference_action (S : OccupationDynamics d m β W) (T : OccupationDynamics d m β V)
    (x : T.H.domain) :
    domainDifference T W x = S.H ⟨(x:MatterOccupation),(S.same_domain T).ge x.property⟩ - T.H x := by
  ext z
  change (W ((Submodule.inclusion T.photon) x)) z - (V ((Submodule.inclusion T.photon) x)) z =
    (S.H ⟨(x:MatterOccupation),(S.same_domain T).ge x.property⟩) z - (T.H x) z
  rw [S.coordinate,T.coordinate]
  let p := (Submodule.inclusion T.photon) x
  let f := (physicalFreeEnergy d m z:ℂ)*(x:MatterOccupation) z
  change (W p) z-(V p) z = (f+(W p) z)-(f+(V p) z)
  ring


private theorem difference_entry (S : OccupationDynamics d m β W) (T : OccupationDynamics d m β V)
    (i : S.index) (j : T.index) :
    ⟪S.basis i,domainDifference T W (T.vector j)⟫ =
      ((S.energy i-T.energy j:ℝ):ℂ)*⟪S.basis i,T.basis j⟫ := by
  let y : S.H.domain := ⟨T.basis j,(S.same_domain T).ge (T.vector j).property⟩
  have sym : S.H.IsFormalAdjoint S.H := by
    have hs := LinearPMap.adjoint_isFormalAdjoint S.self.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp S.self] at hs
  calc
    _ = ⟪S.basis i,S.H y⟫-⟪S.basis i,T.H (T.vector j)⟫ := by
      rw [difference_action S T,inner_sub_right]; rfl
    _ = ⟪S.H (S.vector i),(y:MatterOccupation)⟫-⟪S.basis i,T.H (T.vector j)⟫ := by
      rw [sym (S.vector i) y]; rfl
    _ = _ := by
      have es : S.H (S.vector i)=(S.energy i:ℂ) • S.basis i := (S.eigen i).choose_spec
      have et : T.H (T.vector j)=(T.energy j:ℂ) • T.basis j := (T.eigen j).choose_spec
      rw [es,et,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
      change _*⟪S.basis i,T.basis j⟫-_*_=_
      rw [Complex.ofReal_sub,sub_mul]

private theorem difference_graph_form (T : OccupationDynamics d m β V)
    (W : Interaction.domain d →ₗ[ℂ] MatterOccupation) {C D : ℝ}
    (bw : ∀ x, ‖W x‖≤C*Interaction.graphSize d (x:MatterOccupation))
    (bv : ∀ x, ‖V x‖≤D*Interaction.graphSize d (x:MatterOccupation)) (x : T.H.domain) :
    ‖domainDifference T W x‖^2 ≤ (sqrt 2*(C+D))^2*
      ((⟪(x:MatterOccupation),T.H x⟫).re+(1+T.cost)*‖x‖^2) := by
  let p := (Submodule.inclusion T.photon) x
  have n : ‖domainDifference T W x‖ ≤ (C+D)*Interaction.graphSize d (x:MatterOccupation) :=
    ((norm_sub_le (W p) (V p)).trans (add_le_add (bw p) (bv p))).trans_eq (add_mul ..).symm
  have z := pow_le_pow_left₀ (norm_nonneg _) n 2
  rw [mul_pow] at z
  apply z.trans
  apply (mul_le_mul_of_nonneg_left (T.graph_dominated x) (sq_nonneg _)).trans
  rw [mul_pow,sq_sqrt (by norm_num : 0≤(2:ℝ))]
  exact le_of_eq (by ring)

def occupationHeat (S : OccupationDynamics d m β W) := spectralHeat S.basis S.energy
def occupationGraphHeat (S : OccupationDynamics d m β W) := graphSpectralHeat S.basis S.energy S.cost

/-- The same pair of realized Hamiltonians and the same graph factor occur
at every positive time. The overlap equation follows from self-adjointness
and the shared kinetic action. -/
theorem occupation_duhamel (S : OccupationDynamics d m β W) (T : OccupationDynamics d m β V)
    {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (bw : ∀ x, ‖W x‖≤C*Interaction.graphSize d (x:MatterOccupation))
    (bv : ∀ x, ‖V x‖≤D*Interaction.graphSize d (x:MatterOccupation)) :
    ∃ K : Op MatterOccupation, ‖K‖≤sqrt 2*(C+D) ∧
      (∀ j, K (T.basis j)=((sqrt (1+(T.energy j+T.cost)))⁻¹:ℝ) •
        ((W-V) ⟨T.basis j,T.photon (T.eigen j).choose⟩)) ∧
      ∀ t : ℝ, 0<t →
        IntervalIntegrable (fun s => (occupationHeat S (t-s)).comp (K.comp (occupationGraphHeat T s))) MeasureTheory.volume 0 t ∧
        occupationHeat T t-occupationHeat S t =
          ∫ s in (0:ℝ)..t, (occupationHeat S (t-s)).comp (K.comp (occupationGraphHeat T s)) :=
  physical_duhamel_family S.basis T.basis S.energy T.energy T.H.domain T.vector (fun _ => rfl)
    T.H.toFun (domainDifference T W) S.cost_nonnegative T.cost_nonnegative (by positivity)
    S.energy_lower T.energy_lower (fun j => (T.eigen j).choose_spec)
    (difference_graph_form T W bw bv) (difference_entry S T)

set_option maxHeartbeats 500000 in
/-- A single bounded extension of the unit-coupling interaction realizes
the insertion for every real coupling, including zero. -/
theorem occupation_linear_duhamel (T : OccupationDynamics d m β (0 : Interaction.domain d →ₗ[ℂ] MatterOccupation))
    {C : ℝ} (hC : 0≤C) (bound : ∀ x, ‖W x‖≤C*Interaction.graphSize d (x:MatterOccupation)) :
    ∃ K : Op MatterOccupation, ‖K‖≤sqrt 2*C ∧
      (∀ j, K (T.basis j)=((sqrt (1+(T.energy j+T.cost)))⁻¹:ℝ) •
        W ⟨T.basis j,T.photon (T.eigen j).choose⟩) ∧
      ∀ (g : ℝ) (S : OccupationDynamics d m β ((g:ℂ) • W)) (t : ℝ), 0<t →
        IntervalIntegrable (fun s => (occupationHeat S (t-s)).comp (K.comp (occupationGraphHeat T s)))
          MeasureTheory.volume 0 t ∧
        occupationHeat T t-occupationHeat S t = (g:ℂ) •
          ∫ s in (0:ℝ)..t, (occupationHeat S (t-s)).comp (K.comp (occupationGraphHeat T s)) := by
  have zeroBound (x : Interaction.domain d) : ‖(0 : Interaction.domain d →ₗ[ℂ] MatterOccupation) x‖ ≤
      0*Interaction.graphSize d (x:MatterOccupation) := by simp
  obtain ⟨K,hK,cols⟩ := physical_graph_factor T.basis T.H.domain T.vector (fun _ => rfl)
    T.H.toFun (domainDifference T W) T.energy (show 0≤sqrt 2*C by positivity)
    T.energy_lower (fun j => (T.eigen j).choose_spec)
    (fun x => by simpa only [add_zero] using difference_graph_form T W bound zeroBound x)
  have col (j : T.index) :
      K (T.basis j)=((sqrt (1+(T.energy j+T.cost)))⁻¹:ℝ) •
        W ⟨T.basis j,T.photon (T.eigen j).choose⟩ := by
    simpa only [domainDifference,sub_zero,LinearMap.comp_apply,OccupationDynamics.vector] using cols j
  refine ⟨K,hK,col,?_⟩
  intro g S t ht
  have hi := spectral_product_intervalIntegrable S.basis T.basis S.energy T.energy
    S.cost_nonnegative T.cost_nonnegative S.energy_lower T.energy_lower ht K
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_smul]
  have hscaled : IntervalIntegrable
      (fun s => (occupationHeat S (t-s)).comp ((g:ℂ) • (K.comp (occupationGraphHeat T s))))
      MeasureTheory.volume 0 t := by
    rw [show (fun s => (occupationHeat S (t-s)).comp ((g:ℂ) • (K.comp (occupationGraphHeat T s)))) =
      (g:ℂ) • (fun s => (occupationHeat S (t-s)).comp (K.comp (occupationGraphHeat T s))) by
      funext s; exact ContinuousLinearMap.comp_smul _ _ _]
    exact hi.smul (g:ℂ)
  simpa only [ContinuousLinearMap.comp_smul] using
    (duhamel_two_bases S.basis T.basis S.energy T.energy ht (occupationHeat S) (occupationHeat T)
      (fun s => (g:ℂ) • (K.comp (occupationGraphHeat T s)))
      (fun j => (g:ℂ) • domainDifference T W (T.vector j))
      (fun s hs => spectralHeat_repr S.basis S.energy S.cost_nonnegative S.energy_lower hs)
      (fun s hs => spectralHeat_eigen T.basis T.energy T.cost_nonnegative T.energy_lower hs)
      (fun s hs j => by
        rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,occupationGraphHeat,
          graphSpectralHeat_eigen T.basis T.energy T.cost_nonnegative T.energy_lower hs,
          K.map_smul,cols,←Complex.coe_smul]
        simp only [smul_smul]
        congr 1
        have nz : sqrt (1+(T.energy j+T.cost))≠0 :=
          (sqrt_pos.mpr (by linarith [T.energy_lower j])).ne'
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr nz])
      (fun i j => by
        simpa only [domainDifference,sub_zero,LinearMap.comp_apply,LinearMap.smul_apply]
          using difference_entry S T i j)
      hscaled)

/-- Starting with two photon half-energy bounded symmetric perturbations
alone, construct both compact-resolvent Hamiltonians at the given
temperature and obtain the Bochner Duhamel formula on their shared space. -/
theorem realized_occupation_duhamel {d m β C D : ℝ} (hd : 0<d) (hm : 0<m) (hβ : 0<β)
    (W V : Interaction.domain d →ₗ[ℂ] MatterOccupation) (hC : 0≤C) (hD : 0≤D)
    (bw : ∀ x, ‖W x‖≤C*Interaction.graphSize d (x:MatterOccupation))
    (bv : ∀ x, ‖V x‖≤D*Interaction.graphSize d (x:MatterOccupation))
    (sw : ∀ x y : Interaction.domain d, ⟪W x,(y:MatterOccupation)⟫=⟪(x:MatterOccupation),W y⟫)
    (sv : ∀ x y : Interaction.domain d, ⟪V x,(y:MatterOccupation)⟫=⟪(x:MatterOccupation),V y⟫) :
    ∃ (S : OccupationDynamics d m β W) (T : OccupationDynamics d m β V) (K : Op MatterOccupation),
      S.H.domain=T.H.domain ∧ ‖K‖≤sqrt 2*(C+D) ∧
      (∀ j, K (T.basis j)=((sqrt (1+(T.energy j+T.cost)))⁻¹:ℝ) •
        ((W-V) ⟨T.basis j,T.photon (T.eigen j).choose⟩)) ∧
      ∀ t : ℝ, 0<t →
        IntervalIntegrable (fun s => (occupationHeat S (t-s)).comp (K.comp (occupationGraphHeat T s))) MeasureTheory.volume 0 t ∧
        occupationHeat T t-occupationHeat S t =
          ∫ s in (0:ℝ)..t, (occupationHeat S (t-s)).comp (K.comp (occupationGraphHeat T s)) := by
  obtain ⟨S⟩ := occupationDynamics_exists hd hm hβ W hC bw sw
  obtain ⟨T⟩ := occupationDynamics_exists hd hm hβ V hD bv sv
  obtain ⟨K,norm,cols,allTimes⟩ := occupation_duhamel S T hC hD bw bv
  exact ⟨S,T,K,S.same_domain T,norm,cols,allTimes⟩

end UV.ThermalPair.Smeared
