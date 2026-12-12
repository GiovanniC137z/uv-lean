import UV.ContinueCarrierShellCurrent

/-! The unique finite-section Wick measures and their infinite-section
limits for the invariant current.  All conclusions are coefficientwise
for the linearly coupled classical source. No convergence of a complete
source expansion or existence of dynamical photons is required. -/

noncomputable section
open MeasureTheory Set UV.SectorPlane Filter
open scoped ENNReal Topology

namespace UV.FermionWick

variable {ν ι : Type} [Fintype ν] {T V : Type*} [MeasurableSpace T] [NormedAddCommGroup V]

def shellSection (R : ℕ) : Measure Spatial := volume.restrict (Metric.closedBall 0 R)
instance (R : ℕ) : IsFiniteMeasure (shellSection R) := by
  unfold shellSection
  exact isFiniteMeasure_restrict.mpr (measure_closedBall_lt_top.ne)

def legSection (ν : Type) (R : ℕ) : Set (LegSpace ν) :=
  univ.pi (fun _ => Metric.closedBall 0 R)

theorem shell_restrict (R : ℕ) (σ : Equiv.Perm ν) :
    shellLaw (shellSection R) σ = (shellLaw volume σ).restrict (legSection ν R) := by
  have hs : MeasurableSet (legSection ν R) := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hp : legPair σ ⁻¹' legSection ν R = univ.pi (fun _ => Metric.closedBall 0 R) := by
    ext p
    simp only [legSection,mem_preimage,mem_univ_pi]
    exact ⟨fun h i => h (i,true),fun h j => h (if j.2 then j.1 else σ.symm j.1)⟩
  rw [shellLaw,shellLaw,Measure.restrict_map (legPair_measurable σ) hs,hp,Measure.restrict_pi_pi]
  rfl

theorem shell_limit (μ : Measure T) [IsFiniteMeasure μ] (σ : Equiv.Perm ν)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {G : T × LegSpace ν → Z}
    (hi : Integrable G (μ.prod (shellLaw volume σ))) :
    Tendsto (fun R : ℕ => ∫ z, G z ∂μ.prod (shellLaw (shellSection R) σ)) atTop
      (𝓝 (∫ z, G z ∂μ.prod (shellLaw volume σ))) := by
  haveI : SFinite (shellLaw volume σ) := by unfold shellLaw; infer_instance
  let A := fun R : ℕ => (univ : Set T) ×ˢ legSection ν R
  have hA (R : ℕ) : MeasurableSet (A R) :=
    MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)
  have hm : Monotone A := by
    intro r s hrs z hz
    exact ⟨hz.1,fun j hj => Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hrs) (hz.2 j hj)⟩
  have hu : (⋃ R, A R) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨R,hR⟩ := exists_nat_ge ‖z.2‖
    refine mem_iUnion.mpr ⟨R,mem_univ _,fun j _ => ?_⟩
    simpa using (norm_le_pi_norm z.2 j).trans hR
  have ht := tendsto_setIntegral_of_monotone hA hm hi.integrableOn
  simp only [hu,setIntegral_univ] at ht
  have he (R : ℕ) : μ.prod (shellLaw (shellSection R) σ) =
      (μ.prod (shellLaw volume σ)).restrict (A R) := by
    unfold A
    rw [shell_restrict,← Measure.prod_restrict,Measure.restrict_univ]
  simp_rw [he]
  exact ht

theorem shell_product_law (μ : Measure T) [IsFiniteMeasure μ] (σ : Equiv.Perm ν) :
    μ.prod (shellLaw volume σ) =
      (μ.prod volume).map (Prod.map id (legPair σ)) := by
  simpa only [Measure.map_id,volume_pi] using
    Measure.map_prod_map μ volume measurable_id (legPair_measurable σ)

omit [Fintype ν] in
private theorem order_witness (vs : List ν) (nd : vs.Nodup) :
    ∃ t : ν→ℝ, vs.Pairwise (fun i j => t j < t i) := by
  classical
  have ordered (l : List ν) (hl : l.Nodup) :
      l.Pairwise (fun i j => l.idxOf i < l.idxOf j) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx {i : ν} (hi : i∈l) : x ≠ i := fun h => hl.notMem (h.symm ▸ hi)
      apply List.pairwise_cons.mpr
      constructor
      · intro i hi
        rw [List.idxOf_cons_self,List.idxOf_cons_ne _ (hx hi)]
        exact Nat.succ_pos _
      · apply (ih (List.nodup_cons.mp hl).2).imp_of_mem
        intro i j hi hj hij
        rw [List.idxOf_cons_ne _ (hx hi),List.idxOf_cons_ne _ (hx hj)]
        exact Nat.succ_lt_succ hij
  exact ⟨fun i => -(vs.idxOf i : ℝ), (ordered vs nd).imp
    (fun h => neg_lt_neg (Nat.cast_lt.mpr h))⟩

variable [DecidableEq ι]

/-- Each placement in the L² Wick expansion either vanishes on all
rectangular tests, or determines a unique signed matching law at each
cutoff. Testing this law on the mass-shell kernel converges absolutely
in all charged momenta and ordered times, also after taking the modulus. -/
theorem continuum_current_matching (diamond : Plane V) {m ℓ : ℝ} (hm : 0<m) (hℓ : 0<ℓ)
    {N : ℕ} (hN : 2≤N) (isDensity : ν→Bool) (u : ν→UnitVector Spatial)
    (band : ι→Bool) (row : ι→Fin 4) (a b : ν→ι) (vs : List ν)
    (nd : vs.Nodup) (covers : ∀i:ν, i∈vs)
    (μ : Measure T) [IsFiniteMeasure μ] (tm : T→ν→ℝ) (ht : ∀ i, Measurable (fun x => tm x i))
    (times : ∀ x, vs.Pairwise (fun i j => tm x j < tm x i))
    (χ : T→(ν→Spatial)→ℂ) (hχ : Measurable (Function.uncurry χ))
    (decay : ∀ n : ℕ, ∃ D : ℝ, 0≤D ∧ ∀ x q, ‖χ x q‖*(1+‖q‖)^n ≤ D)
    (es : List (Edge (Slot ν ι))) {n : ℕ} (he : es∈matchings n (sourceWord vs a b)) :
    (∀ (R : ℕ) (r : LegBox ν), amplitude (boxCov (shellSection R) band r) es = 0) ∨
    ∃ σ : Equiv.Perm ν,
      (∀ (R : ℕ) (Y : Measure (LegSpace ν)) [IsFiniteMeasure Y],
        Y = shellLaw (shellSection R) σ ↔
          ∀ r : LegBox ν, (∀ j, MeasurableSet (r j)) →
            amplitude (boxCov (shellSection R) band r) es =
              amplitude (seaCovariance band 0 0) es * Y.real (univ.pi r)) ∧
      let G := fun z : T × LegSpace ν => amplitude (seaCovariance band 0 0) es *
        sourceKernel diamond m ℓ N isDensity u band row a b (tm z.1) (χ z.1) z.2
      Integrable G (μ.prod (shellLaw volume σ)) ∧
      Integrable (fun z : T × (ν→Spatial) => G (z.1,legPair σ z.2)) (μ.prod volume) ∧
      Tendsto (fun R : ℕ => ∫ z, G z ∂μ.prod (shellLaw (shellSection R) σ)) atTop
        (𝓝 (∫ z, G z ∂μ.prod (shellLaw volume σ))) ∧
      Tendsto (fun R : ℕ => ∫ z, ‖G z‖ ∂μ.prod (shellLaw (shellSection R) σ)) atTop
        (𝓝 (∫ z, ‖G z‖ ∂μ.prod (shellLaw volume σ))) := by
  by_cases hz : amplitude (seaCovariance band 0 0) es = 0
  · exact Or.inl (fun R => vanished_box (shellSection R) band es hz)
  obtain ⟨t,ho⟩ := order_witness vs nd
  have hzero : seaCovariance band 0 t = seaCovariance band 0 (0 : ν→ℝ) := by
    funext x y
    simp [seaCovariance]
  obtain ⟨σ,H,Hb⟩ := matching_permutation band 0 t vs nd covers ho a b es n he (by rwa [hzero])
  refine Or.inr ⟨σ,?_,?_⟩
  · intro R Y _
    constructor
    · rintro rfl
      exact shell_amplitude (shellSection R) band vs nd covers a b es he hz σ H
    · intro hY
      exact (unique_shell_law (shellSection R) band vs nd covers a b es he hz σ H Y hY).symm
  let G := fun z : T × LegSpace ν => amplitude (seaCovariance band 0 0) es *
    sourceKernel diamond m ℓ N isDensity u band row a b (tm z.1) (χ z.1) z.2
  have hg : Measurable G := (shell_kernel_measurable diamond hm ℓ N isDensity u band row a b
    tm ht χ hχ).const_mul _
  have hf : Measurable (Prod.map (id : T→T) (legPair σ)) := measurable_id.prodMap (legPair_measurable σ)
  have hj : Integrable (G ∘ (Prod.map id (legPair σ))) (μ.prod volume) := by
    apply continuum_dominated diamond σ (band ∘ a) t (fun i => (Hb i).2.1) hm hℓ hN μ χ decay _ (hg.comp hf)
    rintro ⟨x,p⟩
    change ‖G (x,legPair σ p)‖ ≤ _
    unfold G
    rw [contracted_source diamond m ℓ N isDensity u band row vs nd covers (tm x) (times x)
      a b es he hz σ H (fun i => (Hb i).1),norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) (shell_spin_norm σ es (matching_signs _ _ _ he)
      _ hm p isDensity u _ _)
  have hi : Integrable G (μ.prod (shellLaw volume σ)) := by
    rw [shell_product_law]
    exact (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mpr hj
  exact ⟨hi,hj,shell_limit μ σ hi,shell_limit μ σ hi.norm⟩


open scoped SchwartzMap

omit [Fintype ν] in
private theorem compact_packet_decay {l r : ℝ} (φ : Icc l r → 𝓢(Spatial,ℂ))
    (hc : Continuous φ) (n : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ x q, ‖φ x q‖*(1+‖q‖)^n ≤ D := by
  let s := Finset.Iic ((n,0) : ℕ × ℕ)
  let p := schwartzSeminormFamily ℝ Spatial ℂ
  have hp : Continuous (fun f : 𝓢(Spatial,ℂ) => (s.sup p) f) := by
    refine Seminorm.continuous_of_le ?_ (Seminorm.finset_sup_le_sum _ _)
    change Continuous (fun x => Seminorm.coeFnAddMonoidHom _ _ (∑ i ∈ s, p i) x)
    simp_rw [map_sum, Finset.sum_apply]
    exact continuous_finset_sum _ fun i _ => (schwartz_withSeminorms ℝ Spatial ℂ).continuous_seminorm i
  obtain ⟨D,hD⟩ := isCompact_univ.bddAbove_image
    ((continuous_const (y:=(2:ℝ)^n)).mul (hp.comp hc)).continuousOn
  refine ⟨max D 0,le_max_right _ _,fun x q => ?_⟩
  apply le_trans _ ((hD (mem_image_of_mem _ (mem_univ x))).trans (le_max_left D 0))
  rw [mul_comm]
  simpa only [norm_iteratedFDeriv_zero] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(n,0)) (k:=n) (n:=0) le_rfl le_rfl (φ x) q

/-- Both packet hypotheses of `continuum_current_matching` hold for
products of spatial Schwartz sources varying continuously on a compact
time slab, pulled back along measurable vertex times. -/
theorem slab_schwartz_packets {l r : ℝ} (τ : ν→T→Icc l r) (ht : ∀ i, Measurable (τ i))
    (φ : ν→Icc l r→𝓢(Spatial,ℂ)) (hc : ∀ i, Continuous (φ i)) :
    let χ := fun (x:T) (q:ν→Spatial) => ∏ i, φ i (τ i x) (q i)
    Measurable (Function.uncurry χ) ∧
      ∀ n : ℕ, ∃ D : ℝ, 0≤D ∧ ∀ x q, ‖χ x q‖*(1+‖q‖)^n ≤ D := by
  classical
  constructor
  · apply Finset.measurable_prod
    intro i _
    have he : Continuous (fun z : Icc l r × Spatial => φ i z.1 z.2) :=
      BoundedContinuousFunction.continuous_eval.comp (((SchwartzMap.toBoundedContinuousFunctionCLM ℝ Spatial ℂ).continuous.comp
        ((hc i).comp continuous_fst)).prodMk continuous_snd)
    exact he.measurable.comp (((ht i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  intro n
  choose D hD hb using fun i => compact_packet_decay (φ i) (hc i) n
  refine ⟨∏ i, D i,Finset.prod_nonneg (fun i _ => hD i),fun x q => ?_⟩
  have hpos (s : Finset ν) : 1 ≤ ∏ i ∈ s, (1+‖q i‖) := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod (s:=s)
      (fun _ _ => (zero_le_one : (0:ℝ)≤1)) (fun i _ => le_add_of_nonneg_right (a:=(1:ℝ)) (norm_nonneg (q i)))
  have hq : 1 + ‖q‖ ≤ ∏ i, (1+‖q i‖) := by
    rw [← le_sub_iff_add_le']
    apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hpos _))).mpr
    intro i
    rw [le_sub_iff_add_le',← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_left (by positivity) (hpos _)
  have hp := Finset.prod_le_prod
    (s:=Finset.univ) (fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) n))
    (fun i _ => hb i (τ i x) (q i))
  rw [Finset.prod_mul_distrib,Finset.prod_pow] at hp
  rw [norm_prod]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq n)
    (Finset.prod_nonneg (fun i _ => norm_nonneg _))).trans hp

end UV.FermionWick
