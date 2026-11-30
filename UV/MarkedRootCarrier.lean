import UV.MarkedRootSewing

/-! Common carrier data for the free marked vacuum and the interacting
charged root routings. Reciprocal spacings are lengths along the four unit
chart directions, and the two root charges carry opposite flat shifts. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
namespace UV.MarkedRoot

def reciprocalBasis (D : Fin 4 → ℝ) (hD : ∀ i,0<D i) : NormalReciprocalBasis :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul (fun i => Units.mk0 (D i) (hD i).ne')

def flatShift (D θ : Fin 4 → ℝ) : OSFourSpace := WithLp.toLp 2 (fun i => -(D i*θ i))

/-- The free vacuum trace sums precisely the same carrier momenta which
occur in the charged words, including every reciprocal mode. -/
theorem common_lattice_trace {D : Fin 4 → ℝ} (hD : ∀ i,0<D i) (θ : Fin 4 → ℝ) {t : ℝ} (ht : 0<t) :
    latticeTrace D θ t=3*∑' k : NormalReciprocalLattice (reciprocalBasis D hD),
      exp (-t*‖(k:OSFourSpace)+flatShift D θ‖^2) := by
  let b := reciprocalBasis D hD
  let e := (b.restrictScalars ℤ).equivFun
  rw [lattice_trace_modes hD θ ht]
  congr 1
  rw [← e.symm.toEquiv.tsum_eq (f := fun k : NormalReciprocalLattice b => exp (-t*‖(k:OSFourSpace)+flatShift D θ‖^2))]
  apply tsum_congr
  intro n
  have point (j : Fin 4) : ((e.symm n:OSFourSpace) j)=D j*(n j:ℝ) := by
    have h (i : Fin 4) : ((n i • b i : OSFourSpace) j) = if i=j then D j*(n j:ℝ) else 0 := by
      by_cases hi : i=j
      · subst i
        simp [b,reciprocalBasis,Module.Basis.unitsSMul_apply,Units.smul_def,EuclideanSpace.basisFun_apply,PiLp.smul_apply,mul_comm]
      · simp [b,reciprocalBasis,Module.Basis.unitsSMul_apply,Units.smul_def,EuclideanSpace.basisFun_apply,PiLp.smul_apply,EuclideanSpace.single_apply,hi,Ne.symm hi]
    change (((b.restrictScalars ℤ).equivFun.symm n : NormalReciprocalLattice b):OSFourSpace) j=_
    rw [Module.Basis.equivFun_symm_apply,Submodule.coe_sum]
    simp only [Submodule.coe_smul_of_tower,Module.Basis.restrictScalars_apply]
    change (EuclideanSpace.proj j : OSFourSpace →L[ℝ] ℝ) (∑ i,n i • b i)=_
    rw [map_sum]
    change (∑ i,(n i • b i : OSFourSpace) j)=_
    simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [EuclideanSpace.norm_sq_eq]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  change (D i*((n i:ℝ)-θ i))^2=‖((e.symm n:OSFourSpace) i)+ -(D i*θ i)‖^2
  rw [Real.norm_eq_abs,sq_abs,point]
  ring

/-- Use a single off-lattice shift in both root sectors. Each shift along
a word is an actual reciprocal momentum. Its spectral gap is derived. -/
def routedRoots {I L : ℕ} (b : NormalReciprocalBasis) (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (sgn : Fin L → Bool) (s u n : Fin L → ℕ) (E : ℝ) (hE : 0≤E)
    (c : (i : Fin L) → (Fin I → NormalReciprocalLattice b) → Fin (s i+1) → NormalReciprocalLattice b)
    (hc : ∀ i p j,‖(c i p j:OSFourSpace)‖≤E+∑ d,‖(p d:OSFourSpace)‖)
    (v w : Fin I → UnitVector OSFourSpace) : RootRouting I L b where
  segments := s
  linearMarks := u
  timePower := n
  holonomy i := if sgn i then a else -a
  gap := (holonomy_gap b ha).choose
  gap_pos := (holonomy_gap b ha).choose_spec.1
  externalSize := E
  external_nonneg := hE
  shift i p j := c i p j
  shift_le := hc
  shifted_gap i p k j := by
    obtain ⟨hp,hm⟩ := (holonomy_gap b ha).choose_spec.2 (k+c i p j)
    split
    · simpa only [Submodule.coe_add,add_right_comm] using hp
    · simpa only [Submodule.coe_add,sub_eq_add_neg,add_right_comm] using hm
  incoming := v
  outgoing := w

/-- The strict free-vacuum conditions integrate every routed finite graph
on this torus. At the matched endpoint the same bound suffices when the
computed inverse-power cost is below d+1. -/
theorem rectangular_graph {I L : ℕ} {D θ : Fin 4 → ℝ} (hD : ∀ i,0<D i)
    (R : RootRouting I L (reciprocalBasis D hD)) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (w : X → (i : Fin L) → Fin (R.segments i+1) → ℝ)
    (hw : ∀ s i j,0≤w s i j) (hw1 : ∀ s i,∑ j,w s i j=1)
    {d q E : ℝ} (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hz : u 0=0)
    (hp : ∀ r∈Ioo 0 1, 0<u r) (h₁ : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r)
    (h₂ : ∀ r∈Ioo 0 1, HasDerivAt g ((UV.HeatLinkGround.potential d q r-E)*u r) r)
    (hcrit : 6<d-1 ∨ (d-1=6 ∧ (3*carrierVolume D/(16*π^3)<2*q/(d-1) ∨
      (2*q/(d-1)=3*carrierVolume D/(16*π^3) ∧ (R.costPower:ℝ)<d+1))))
    {K : ℝ} (hK : 0≤K) (F : ℝ × Samples I L (reciprocalBasis D hD) X → ℂ) (hm : Measurable F)
    (hb : ∀ r∈Ioc (0:ℝ) 1, ∀ s p z, (∀ i,0<(z i).2) → ‖F (r,s,p,z)‖ ≤
      (K*weighted (freeLog (latticeTrace D θ)) u 0 r) * R.rawBudget r p z (w s)) :
    Integrable F (graphLaw I L (reciprocalBasis D hD) μ) :=
  R.graph_integrable μ w hw hw1 _ u ((lattice_marked_threshold hD θ hd hq u g hu hz hp h₁ h₂ _).mpr hcrit)
    hK F hm hb

end UV.MarkedRoot
