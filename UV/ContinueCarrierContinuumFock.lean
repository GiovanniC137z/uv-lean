import UV.ContinueCompressedModesFockVerification

/-! Continuum contractions on a bounded momentum section.  Each leg is
an L² vector, with spin and energy band in the discrete orbital index.
We determine the finite Wick measures on *all* leg momenta from the
exterior vacuum on rectangular tests. The diagonal comes from the L²
pairing, without a pointwise Kronecker delta on continuum momenta. -/

noncomputable section
open MeasureTheory Set UV.SectorPlane
open scoped ENNReal

namespace UV.FermionWick

variable {ν ι : Type} [DecidableEq ι]

abbrev LegBox (ν : Type) := ν × Bool → Set Spatial
abbrev LegSpace (ν : Type) := ν × Bool → Spatial
abbrev Shell (ι : Type) (μ : Measure Spatial) := ι → Lp ℂ 2 μ

def smearCreates (μ : Measure Spatial) [IsFiniteMeasure μ] (band : ι→Bool)
    (r : LegBox ν) (hr : ∀ j, MeasurableSet (r j)) (x : Slot ν ι) : Shell ι μ :=
  fun i => if x.create = band x.orbital ∧ i = x.orbital then
    indicatorConstLp 2 (hr (x.vertex,x.create)) (measure_ne_top μ _) 1 else 0

def smearRemoves (μ : Measure Spatial) [IsFiniteMeasure μ] (band : ι→Bool)
    (r : LegBox ν) (hr : ∀ j, MeasurableSet (r j)) (x : Slot ν ι) :
    Module.Dual ℂ (Shell ι μ) :=
  if x.create = band x.orbital then 0 else
    (innerSL ℂ (indicatorConstLp 2 (hr (x.vertex,x.create)) (measure_ne_top μ _) (1:ℂ))).toLinearMap.comp
      (LinearMap.proj x.orbital)

def boxCov (μ : Measure Spatial) (band : ι→Bool) (r : LegBox ν) (x y : Slot ν ι) : ℂ :=
  seaCovariance band 0 0 x y * μ.real (r (x.vertex,x.create) ∩ r (y.vertex,y.create))

theorem shell_contraction (μ : Measure Spatial) [IsFiniteMeasure μ] (band : ι→Bool)
    (r : LegBox ν) (hr : ∀ j, MeasurableSet (r j)) (x y : Slot ν ι) :
    smearRemoves μ band r hr x (smearCreates μ band r hr y) = boxCov μ band r x y := by
  by_cases hxy : x.orbital = y.orbital
  · by_cases hx : x.create = band x.orbital
    · simp [smearRemoves,boxCov,seaCovariance,hx]
    · by_cases hy : y.create = band x.orbital
      · simp [smearRemoves,smearCreates,boxCov,seaCovariance,hx,hy,hxy.symm,
          L2.inner_indicatorConstLp_indicatorConstLp,Complex.real_smul]
      · simp [smearRemoves,smearCreates,boxCov,seaCovariance,hx,hy,hxy.symm]
  · by_cases hx : x.create = band x.orbital <;>
      simp [smearRemoves,smearCreates,boxCov,seaCovariance,hx,hxy]

theorem continuum_vacuum_wick (μ : Measure Spatial) [IsFiniteMeasure μ] (band : ι→Bool)
    (r : LegBox ν) (hr : ∀ j, MeasurableSet (r j)) (xs : List (Block (Slot ν ι))) :
    vacuum (state (smearCreates μ band r hr) (smearRemoves μ band r hr) xs) =
      ((matchings (slots xs).length xs).map (amplitude (boxCov μ band r))).sum := by
  simpa only [shell_contraction] using vacuum_wick (smearCreates μ band r hr)
    (smearRemoves μ band r hr) (slots xs).length xs (le_refl _)

/-- One independent continuous momentum per created slot. -/
def legPair (σ : Equiv.Perm ν) (p : ν→Spatial) : LegSpace ν :=
  fun j => p (if j.2 then j.1 else σ.symm j.1)

theorem legPair_measurable (σ : Equiv.Perm ν) : Measurable (legPair σ) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

variable [Fintype ν]

def shellLaw (μ : Measure Spatial) (σ : Equiv.Perm ν) : Measure (LegSpace ν) :=
  (Measure.pi (fun _ : ν => μ)).map (legPair σ)

instance (μ : Measure Spatial) [IsFiniteMeasure μ] (σ : Equiv.Perm ν) :
    IsFiniteMeasure (shellLaw μ σ) := by unfold shellLaw; infer_instance

theorem shellLaw_box (μ : Measure Spatial) [IsFiniteMeasure μ] (σ : Equiv.Perm ν)
    (r : LegBox ν) (hr : ∀ j, MeasurableSet (r j)) :
    shellLaw μ σ (univ.pi r) = ∏ i, μ (r (i,true) ∩ r (σ i,false)) := by
  rw [shellLaw,Measure.map_apply (legPair_measurable σ) (MeasurableSet.univ_pi hr)]
  have hp : legPair σ ⁻¹' (univ.pi r) = univ.pi (fun i => r (i,true) ∩ r (σ i,false)) := by
    ext p
    simp only [mem_preimage,mem_univ_pi,legPair,mem_inter_iff]
    constructor
    · intro h i
      exact ⟨h (i,true),by simpa using h (σ i,false)⟩
    · rintro h ⟨i,b⟩
      cases b
      · simpa using (h (σ.symm i)).2
      · exact (h i).1
  rw [hp,Measure.pi_pi]

private theorem law_ext {X Y : Measure (LegSpace ν)} [IsFiniteMeasure X]
    (h : ∀ r : LegBox ν, (∀ j, MeasurableSet (r j)) → X (univ.pi r) = Y (univ.pi r)) :
    X = Y := by
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ) (generateFrom_pi (α:=fun _ : ν×Bool => Spatial)).symm
    (IsPiSystem.pi (fun _ => MeasurableSpace.isPiSystem_measurableSet)) (iUnion_const _) ?_
    (fun _ => measure_ne_top _ _) ?_
  · intro _
    exact ⟨fun _ => univ,mem_univ_pi.mpr fun _ => (show MeasurableSet (univ : Set Spatial) from MeasurableSet.univ),by simp⟩
  · rintro _ ⟨r,hr,rfl⟩
    exact h _ (mem_univ_pi.mp hr)

omit [DecidableEq ι] in
theorem matching_product (vs : List ν) (nd : vs.Nodup) (covers : ∀i:ν, i∈vs) (a b : ν→ι)
    (es : List (Edge (Slot ν ι))) {n : ℕ} (he : es∈matchings n (sourceWord vs a b))
    (f : Slot ν ι→ℂ) :
    (es.map (fun e => f e.first * f e.second)).prod =
      ∏ i, (f ⟨i,true,a i⟩ * f ⟨i,false,b i⟩) := by
  classical
  have h₀ (l : List (Edge (Slot ν ι))) :
      ((endpoints l).map f).prod = (l.map (fun e => f e.first * f e.second)).prod := by
    induction l with
    | nil => rfl
    | cons e es ih =>
      change f _ * (f _ * ((endpoints es).map f).prod) = _
      rw [ih]
      simp only [List.map_cons,List.prod_cons,mul_assoc]
  let g := fun i => f ⟨i,true,a i⟩ * f ⟨i,false,b i⟩
  have h₁ (l : List ν) : ((slots (sourceWord l a b)).map f).prod = (l.map g).prod := by
    induction l with
    | nil => rfl
    | cons i vs ih =>
      change f _ * (f _ * ((slots (sourceWord vs a b)).map f).prod) = _
      rw [ih]
      simp only [List.map_cons,List.prod_cons,g,mul_assoc]
  have hall : vs.toFinset = Finset.univ := by ext i; simp [covers]
  rw [← h₀,((matching_uses_all n _ _ he).map f).prod_eq,h₁,← List.prod_toFinset _ nd,hall]

theorem shell_amplitude (μ : Measure Spatial) [IsFiniteMeasure μ] (band : ι→Bool)
    (vs : List ν) (nd : vs.Nodup) (covers : ∀i:ν, i∈vs) (a b : ν→ι)
    (es : List (Edge (Slot ν ι))) {n : ℕ} (he : es∈matchings n (sourceWord vs a b))
    (hne : amplitude (seaCovariance band 0 0) es ≠ 0)
    (σ : Equiv.Perm ν) (hσ : ∀ e∈es, σ (select true e).vertex=(select false e).vertex)
    (r : LegBox ν) (hr : ∀ j, MeasurableSet (r j)) :
    amplitude (boxCov μ band r) es =
      amplitude (seaCovariance band 0 0) es * (shellLaw μ σ).real (univ.pi r) := by
  let g := fun i => (μ.real (r (i,true) ∩ r (σ i,false)) : ℂ)
  let f : Slot ν ι→ℂ := fun x => if x.create then g x.vertex else 1
  have eq : (es.map (edgeWeight (boxCov μ band r))) =
      es.map (fun e => edgeWeight (seaCovariance band 0 0) e * (f e.first*f e.second)) := by
    apply List.map_congr_left
    intro e hem
    obtain ⟨_,hx,hy⟩ := nonzero_edge band 0 0 es hne e hem
    have opp : e.first.create ≠ e.second.create := hy.symm ▸ hx
    have hh := hσ e hem
    rw [edgeWeight,edgeWeight,boxCov,mul_assoc]
    congr 1
    congr 1
    cases h₁ : e.first.create <;> cases h₂ : e.second.create <;>
      simp [select,h₁,h₂] at hh opp
    · simp [f,g,h₁,h₂,hh,inter_comm]
    · simp [f,g,h₁,h₂,hh]
  rw [amplitude,eq,List.prod_map_mul,matching_product vs nd covers a b es he,
      measureReal_def,shellLaw_box μ σ r hr,ENNReal.toReal_prod,Complex.ofReal_prod]
  simp only [f,if_true,Bool.false_eq_true,if_false,mul_one]
  rfl

/-- The representation of each nonvanishing signed Wick term is unique
among finite measures multiplied by its prescribed fermionic sign. -/
theorem unique_shell_law (μ : Measure Spatial) [IsFiniteMeasure μ] (band : ι→Bool)
    (vs : List ν) (nd : vs.Nodup) (covers : ∀i:ν, i∈vs) (a b : ν→ι)
    (es : List (Edge (Slot ν ι))) {n : ℕ} (he : es∈matchings n (sourceWord vs a b))
    (hne : amplitude (seaCovariance band 0 0) es ≠ 0)
    (σ : Equiv.Perm ν) (hσ : ∀ e∈es, σ (select true e).vertex=(select false e).vertex)
    (Y : Measure (LegSpace ν)) [IsFiniteMeasure Y]
    (hY : ∀ r : LegBox ν, (∀ j, MeasurableSet (r j)) →
      amplitude (boxCov μ band r) es =
        amplitude (seaCovariance band 0 0) es * Y.real (univ.pi r)) :
    shellLaw μ σ = Y := by
  apply law_ext
  intro r hr
  have h := (shell_amplitude μ band vs nd covers a b es he hne σ hσ r hr).symm.trans (hY r hr)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (Complex.ofReal_injective (mul_left_cancel₀ hne h))

end UV.FermionWick
