import UV.CuspFinishLower

/-! A countable code for an entire interacting eigenbasis, including
multiplicities. We use the fixed free graph coordinates for all depths. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory UV.SectorPlane
open scoped ComplexInnerProductSpace

abbrev SpectrumCode := ℕ → MatterOccupation × ℝ
def level (c : SpectrumCode) (j : ℕ) := (c j).2
def state (d m : ℝ) (c : SpectrumCode) (j : ℕ) := liftVector d m (c j).1
def validSpectrum {L κ : ℝ} (hL : 0<L) (hκ : 0<κ) (m g : ℝ) (r : Depth)
    (c : SpectrumCode) : Prop :=
  (∃ b : HilbertBasis ℕ ℂ MatterOccupation, ∀ j, state (lattice hL) m c j = b j) ∧
  ∀ j, liftedAction hL hκ m g r (c j).1 =
    (level c j:ℂ) • state (lattice hL) m c j

private theorem countable_reindex {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ MatterOccupation) :
    ∃ (σ : ℕ ≃ ι) (v : HilbertBasis ℕ ℂ MatterOccupation), ∀ j, b (σ j)=v j := by
  haveI : Infinite ι := by
    by_contra! h
    letI := Fintype.ofFinite ι
    letI := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    have lin := (comparisonBasis.orthonormal.comp freeOccupationEquiv freeOccupationEquiv.injective).linearIndependent
    exact Infinite.not_finite (α := JointOccupation) lin.finite
  obtain ⟨σ⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
  have hn := b.orthonormal.comp σ σ.injective
  have h : ⊤ ≤ (Submodule.span ℂ (range (b ∘ σ))).topologicalClosure := by
    rw [σ.surjective.range_comp,b.dense_span]
  refine ⟨σ,HilbertBasis.mk hn h,?_⟩
  rw [HilbertBasis.coe_mk]
  intro
  rfl

private theorem shifted_range_iff (d m : ℝ) {a : ℝ} (ha : 0<a) (x : MatterOccupation) :
    x ∈ LinearMap.range (physicalFreeResolvent d m ha).toLinearMap ↔
      Memℓp (fun z => (physicalFreeEnergy d m z:ℂ)*x z) 2 := by
  constructor
  · rintro ⟨y,rfl⟩
    convert lp.memℓp (y-(a:ℂ) • physicalFreeResolvent d m ha y) using 1
    exact funext fun z => (physical_free_component ha y z).symm
  · intro h
    apply (shiftedDiagonal_range _ _ ha _).mpr
    convert ((lp.memℓp x).const_smul (a:ℂ)).add h using 1
    funext z
    simp [Complex.ofReal_add]
    ring

/-- A single graph for all codes at a given depth. The operator domain is
precisely the range of the reference resolvent, independently of depth. -/
def magneticGraph {L κ : ℝ} (hL : 0<L) (hκ : 0<κ) (m g : ℝ) (r : Depth)
    (H : MatterOccupation →ₗ.[ℂ] MatterOccupation) : Prop :=
  IsSelfAdjoint H ∧ (∀ x : MatterOccupation, x ∈ H.domain ↔
    x ∈ LinearMap.range (liftVector (lattice hL) m).toLinearMap) ∧
  ∀ u : MatterOccupation, ∃ hu : liftVector (lattice hL) m u ∈ H.domain,
    H ⟨_,hu⟩ = liftedAction hL hκ m g r u

theorem magnetic_graph_and_code {L κ m : ℝ} (hL : 0<L) (hκ : 0<κ) (hm : 0<m) (g : ℝ) (r : Depth) :
    (∃ (a : ℝ) (R : EndOp) (hR : Function.Injective R), IsCompactOperator R ∧
      magneticGraph hL hκ m g r (thermalShiftedInverse R hR a)) ∧
    ∃ c, validSpectrum hL hκ m g r c := by
  let d := lattice hL
  have hd := lattice_pos hL
  obtain ⟨a,ha,R,hR,_,hself,hcompact,dom,action,_,_,base⟩ :=
    projected_occupation_hamiltonian hd hm (pow_pos hL 3) hκ r.2.1 g (position L) direction
      (position_measurable L) direction_measurable (standingMode hd L) (standing_modes_orthonormal hd hL)
  let H := thermalShiftedInverse R hR a
  have dom1 (x : MatterOccupation) : x∈H.domain ↔ x∈LinearMap.range (liftVector d m).toLinearMap :=
    (dom x).trans (shifted_range_iff d m zero_lt_one x).symm
  have act (u : MatterOccupation) : ∃ hu : liftVector d m u ∈ H.domain,
      H ⟨_,hu⟩=liftedAction hL hκ m g r u := by
    have hu : liftVector d m u ∈ H.domain := (dom1 _).mpr ⟨u,rfl⟩
    obtain ⟨y,ey⟩ := (shifted_range_iff d m ha _).mpr ((dom _).mp hu)
    change physicalFreeResolvent d m ha y=liftVector d m u at ey
    obtain ⟨hy,ay⟩ := action y
    have dx : freeResolventToPhotonDomain d m ha y=liftDomain d m u := Subtype.ext ey
    have kx : y-(a:ℂ) • physicalFreeResolvent d m ha y = u-liftVector d m u := by
      ext z
      have h := physical_free_component (d:=d) (m:=m) zero_lt_one u z
      rw [Complex.ofReal_one,one_smul] at h
      rw [physical_free_component,ey]
      exact h.symm
    refine ⟨hu,?_⟩
    rw [show (⟨_,hu⟩ : H.domain)=⟨_,hy⟩ from Subtype.ext ey.symm,ay]
    change y-(a:ℂ) • physicalFreeResolvent d m ha y+magnetic hL hκ g r (freeResolventToPhotonDomain d m ha y)=_
    rw [kx,dx]
    rfl
  refine ⟨⟨a,R,hR,hcompact,hself,dom1,act⟩,?_⟩
  obtain ⟨ι,count,b,E,eig,_⟩ := base 1 zero_lt_one
  obtain ⟨σ,v,relabel⟩ := countable_reindex b
  have range (j : ℕ) : b (σ j) ∈ LinearMap.range (liftVector d m).toLinearMap :=
    (dom1 _).mp (eig _).choose
  choose u bu using range
  refine ⟨fun j => (u j,E (σ j)),⟨v,fun j => (bu j).trans (relabel j)⟩,?_⟩
  intro j
  have hv : liftVector d m (u j)=b (σ j) := bu j
  obtain ⟨hu,au⟩ := act (u j)
  change liftedAction hL hκ m g r (u j)=(E (σ j):ℂ) • liftVector d m (u j)
  rw [←au,show (⟨_,hu⟩ : H.domain) = ⟨_,(eig (σ j)).choose⟩ from Subtype.ext hv,
    (eig _).choose_spec,hv]

end UV.ThermalPair.Smeared.Interaction.Cube
