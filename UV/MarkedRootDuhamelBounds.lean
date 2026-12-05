import UV.MarkedRootDuhamelSewing
import UV.PowerRadialLaw
import UV.MarkedFourierExhaustion

/-! The complete labelled sewn term and the same normalized radial source
have an absolute integral, including all proper times, every independent
photon, all circulating charged momenta and the physical simplex law. -/

noncomputable section

open MeasureTheory Set Filter Real UV.SectorPlane
open scoped Topology
namespace UV.MarkedRoot.OrderedAction

variable {I L : ℕ} {b : NormalReciprocalBasis} {H : Type*} [Fintype H] [DecidableEq H]
variable (W : DuhamelWords I L H)

omit [Fintype H] [DecidableEq H] in
private theorem closure_abs_bound (A : Probes b (End I H)) (i : Fin L) (k : NormalReciprocalLattice b) :
    |W.closureWeight A i k| ≤ 1 := by
  unfold DuhamelWords.closureWeight diagonalData
  split <;> norm_num

omit [DecidableEq H] in
private theorem DuhamelWords.remaining_factor_bound
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (p : Fin I → NormalReciprocalLattice b) (u v : Fin I → UnitVector OSFourSpace) {r : ℝ} (hr : 0≤r)
    (z : Fin L → NormalReciprocalLattice b × ℝ) :
    |W.remainingFactor ext hext p u v r z| ≤ |W.graphConstant| := by
  have h₁ : (∏ h : H, |exp (-r * ‖(ext h:OSFourSpace)‖)|) ≤ 1 := by
    apply (Finset.prod_le_prod (g := fun _ => (1 : ℝ)) (fun _ _ => abs_nonneg _)
      (fun h _ => ?_)).trans_eq (by simp)
    rw [abs_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (norm_nonneg _)
  have h₂ : (∏ i, |W.closureWeight (endpointProbes ext hext p u v) i (z i).1|) ≤ 1 :=
    (Finset.prod_le_prod (g := fun _ => (1 : ℝ)) (fun _ _ => abs_nonneg _)
      (fun i _ => closure_abs_bound W _ i _)).trans_eq (by simp)
  simp only [DuhamelWords.remainingFactor, abs_mul, Finset.abs_prod]
  calc
    _ ≤ (|W.graphConstant| * 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) h₂
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = _ := by ring

omit [DecidableEq H] in
private theorem DuhamelWords.remaining_factor_measurable {X : Type*} [MeasurableSpace X]
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (u v : Fin I → UnitVector OSFourSpace) :
    Measurable (fun z : ℝ × Samples I L b X => W.remainingFactor ext hext z.2.2.1 u v z.1 z.2.2.2) := by
  haveI : Countable (NormalReciprocalLattice b) := inferInstanceAs (Countable (Submodule.span ℤ (Set.range (fun i : Fin 4 => b i))))
  let P := fun z : ℝ × Samples I L b X => z.2.2.1
  let K := fun z : ℝ × Samples I L b X => z.2.2.2
  have hp : Measurable P := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hk : Measurable K := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hclosure (i : Fin L) : Measurable (fun z : ℝ × Samples I L b X =>
      W.closureWeight (endpointProbes ext hext (P z) u v) i (K z i).1) :=
    (measurable_of_countable (fun x : (Fin I → NormalReciprocalLattice b) × NormalReciprocalLattice b =>
      W.closureWeight (endpointProbes ext hext x.1 u v) i x.2)).comp
        (hp.prodMk (measurable_fst.comp ((measurable_pi_apply i).comp hk)))
  unfold DuhamelWords.remainingFactor
  exact (measurable_const.mul (Finset.measurable_prod _ (fun h _ =>
    (by fun_prop : Measurable (fun z : ℝ × Samples I L b X => exp (-z.1 * ‖(ext h:OSFourSpace)‖)))))).mul
    (Finset.measurable_prod _ (fun i _ => hclosure i))

/-- The literal sewn Duhamel term, with every fixed external probe and
both signed insertion types retained, has a full absolute integral. -/
theorem DuhamelWords.absolute_sewn_integral
    (hall : W.allEnds.Perm ((Finset.univ : Finset (End I H)).toList))
    (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (u v : Fin I → UnitVector OSFourSpace)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → (i : Fin L) → Fin ((W.labels i).length+1) → ℝ)
    (hwm : ∀ i j,Measurable fun x => w x i j) (hw : ∀ s i j,0≤w s i j) (hw1 : ∀ s i,∑ j,w s i j=1)
    {d q E : ℝ} (hd : 1<d) (hq : 0<q) (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (hz : f 0=0)
    (hp : ∀ r∈Ioo 0 1,0<f r) (h₁ : ∀ r∈Ioo 0 1,HasDerivAt f (g r) r)
    (h₂ : ∀ r∈Ioo 0 1,HasDerivAt g ((UV.HeatLinkGround.potential d q r-E)*f r) r)
    (hcrit : 6<d-1 ∨ (d-1=6 ∧ 3*torusVolume b/(16*π^3)<2*q/(d-1))) :
    Integrable (fun z : ℝ × Samples I L b X => weighted (freeLog (basisTrace b a)) f 0 z.1 *
      W.sewnCoefficient a ext hext z.2.2.1 u v z.1 z.2.2.2 (w z.2.1)) (graphLaw I L b μ) := by
  let R := W.routing a ha ext u v
  let M := W.marks a ha ext hext u v
  let F := fun z : ℝ × Samples I L b X => weighted (freeLog (basisTrace b a)) f 0 z.1 *
    M.amplitude z.1 z.2.2.1 z.2.2.2 (w z.2.1)
  let B := fun z : ℝ × Samples I L b X => W.remainingFactor ext hext z.2.2.1 u v z.1 z.2.2.2
  have hI : Integrable F (graphLaw I L b μ) :=
    basis_amplitude_integrable b a M μ w hwm hw hw1 hd hq f g hf hz hp h₁ h₂
      (hcrit.imp id (fun h => ⟨h.1,Or.inl h.2⟩))
  have hB : Measurable B := W.remaining_factor_measurable ext hext u v
  apply (hI.bdd_mul' (c := |W.graphConstant|) hB.aestronglyMeasurable ?_).congr
  · refine Eventually.of_forall fun z => ?_
    dsimp only
    rw [W.sewn_coefficient_eq hall a ha ext hext z.2.2.1 u v z.1 z.2.2.2 (w z.2.1)]
    change B z * (_ * M.amplitude _ _ _ _) = _ * (B z * M.amplitude _ _ _ _)
    ring
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
    change ‖B z‖ ≤ |W.graphConstant|
    rw [Real.norm_eq_abs]
    exact W.remaining_factor_bound ext hext z.2.2.1 u v hz.1.le z.2.2.2

/-- The zero Fourier photon mode is absent in each assembled coefficient. -/
theorem DuhamelWords.sewn_zero_photon
    (hall : W.allEnds.Perm ((Finset.univ : Finset (End I H)).toList))
    (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (p : Fin I → NormalReciprocalLattice b) (u v : Fin I → UnitVector OSFourSpace) (r : ℝ)
    (z : Fin L → NormalReciprocalLattice b × ℝ)
    (w : (i : Fin L) → Fin ((W.labels i).length+1) → ℝ) (j : Fin I) (hj : p j = 0) :
    W.sewnCoefficient a ext hext p u v r z w = 0 := by
  rw [W.sewn_coefficient_eq hall a ha ext hext p u v r z w]
  unfold Marks.amplitude
  have he : sewnPhoton r ((W.routing a ha ext u v).incoming j) ((W.routing a ha ext u v).outgoing j) (p j) = 0 := by
    simp [hj,sewnPhoton,HeatLinkMarks.photon]
  have hprod : (∏ x,sewnPhoton r ((W.routing a ha ext u v).incoming x)
      ((W.routing a ha ext u v).outgoing x) (p x)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) he
  simp only [hprod,zero_mul,mul_zero]

/-- Independent normalized physical chambers. Values outside the chamber
are assigned a valid zero-to-one simplex vector, and have zero measure. -/
abbrev DuhamelWords.SimplexSpace := (i : Fin L) → Fin (W.labels i).length → ℝ

def DuhamelWords.simplexMeasure : Measure W.SimplexSpace := Measure.pi (fun i => simplexLaw (W.labels i).length)

instance : IsProbabilityMeasure W.simplexMeasure := by unfold DuhamelWords.simplexMeasure; infer_instance

def DuhamelWords.simplexFractions (x : W.SimplexSpace) (i : Fin L) (j : Fin ((W.labels i).length+1)) : ℝ := by
  classical
  exact if x i∈directionalOrderedSet (W.labels i).length then fraction (x i) j else if j=0 then 1 else 0

omit [Fintype H] [DecidableEq H] in
theorem DuhamelWords.simplex_fractions_nonnegative (x : W.SimplexSpace) (i : Fin L)
    (j : Fin ((W.labels i).length+1)) : 0 ≤ W.simplexFractions x i j := by
  unfold DuhamelWords.simplexFractions
  split
  · rename_i hx; exact (fractions_positive hx j).le
  · split <;> norm_num

omit [Fintype H] [DecidableEq H] in
theorem DuhamelWords.simplex_fractions_sum (x : W.SimplexSpace) (i : Fin L) :
    ∑ j,W.simplexFractions x i j = 1 := by
  by_cases h : x i∈directionalOrderedSet (W.labels i).length
  · simpa only [DuhamelWords.simplexFractions,if_pos h] using fractions_sum (x i)
  · simp [DuhamelWords.simplexFractions,h]

open private elapsed_continuous from UV.MarkedActionFactors

omit [Fintype H] [DecidableEq H] in
theorem DuhamelWords.simplex_fractions_measurable (i : Fin L) (j : Fin ((W.labels i).length+1)) :
    Measurable (fun x : W.SimplexSpace => W.simplexFractions x i j) := by
  have hc : Continuous (fun t : Fin (W.labels i).length → ℝ => fraction t j) := elapsed_continuous 1 j
  have hm : Measurable (fun x : W.SimplexSpace => x i) := measurable_pi_apply i
  have hs : MeasurableSet {x : W.SimplexSpace | x i ∈ directionalOrderedSet (W.labels i).length} :=
    (directionalOrderedSet_open (W.labels i).length).measurableSet.preimage hm
  exact (hc.measurable.comp hm).ite hs measurable_const

omit [Fintype H] [DecidableEq H] in
theorem DuhamelWords.simplex_fractions_ae :
    ∀ᵐ x ∂W.simplexMeasure, ∀ i : Fin L, ∀ j, W.simplexFractions x i j = fraction (x i) j := by
  apply Filter.eventually_all.2
  intro i
  have h : ∀ᵐ t ∂simplexLaw (W.labels i).length, t ∈ directionalOrderedSet (W.labels i).length :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (directionalOrderedSet_open _).measurableSet)
  have h' : ∀ᵐ x ∂W.simplexMeasure, x i ∈ directionalOrderedSet (W.labels i).length :=
    (measurePreserving_eval (fun i : Fin L => simplexLaw (W.labels i).length) i).quasiMeasurePreserving.ae h
  filter_upwards [h'] with x hx j
  simp [DuhamelWords.simplexFractions,hx]

/-- The actual normalized lowest Friedrichs mode integrates every
labelled graph at the printed strict threshold. This same mode supplies
the strictly positive normalization for every graph at every fixed order. -/
theorem DuhamelWords.actual_ground_sewn_integrable
    (hall : W.allEnds.Perm ((Finset.univ : Finset (End I H)).toList))
    (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (u v : Fin I → UnitVector OSFourSpace)
    {d : ℝ} (hd : 1<d) (J : UV.HeatLinkGround.Charge)
    (hcrit : 6 < d-1 ∨ (d-1=6 ∧ 3*torusVolume b/(16*π^3)<2*UV.HeatLinkGround.charge J/(d-1))) :
    let f := (UV.HeatLinkGround.lowest hd J).u
    let Z := ∫ r in Ioc 0 1,weighted (freeLog (basisTrace b a)) f 0 r
    let F := fun z : ℝ × Samples I L b W.SimplexSpace => weighted (freeLog (basisTrace b a)) f 0 z.1 *
      W.sewnCoefficient a ext hext z.2.2.1 u v z.1 z.2.2.2 (W.simplexFractions z.2.1)
    0 < Z ∧ Integrable F (graphLaw I L b W.simplexMeasure) ∧
      Integrable (fun z => F z / Z) (graphLaw I L b W.simplexMeasure) := by
  intro f Z F
  let G := UV.HeatLinkGround.lowest hd J
  have hq := zero_lt_one.trans_le (UV.HeatLinkGround.charge_ge_one J)
  have hI : IntegrableOn (weighted (freeLog (basisTrace b a)) f 0) (Ioc 0 1) :=
    (basis_radial_threshold b a hd hq f G.gradient G.continuous.continuousOn G.zero G.positive G.first G.second 0).mpr
      (hcrit.imp id (fun h => ⟨h.1,Or.inl h.2⟩))
  have hZ := marked_normalization_pos G.positive hI
  have hf : Integrable F (graphLaw I L b W.simplexMeasure) :=
    W.absolute_sewn_integral hall a ha ext hext u v W.simplexMeasure W.simplexFractions
      W.simplex_fractions_measurable W.simplex_fractions_nonnegative W.simplex_fractions_sum hd hq f G.gradient
      G.continuous.continuousOn G.zero G.positive G.first G.second hcrit
  exact ⟨hZ,hf,hf.div_const _⟩

/-- Removal of the common momentum cutoff gives the same normalized graph,
in integrated absolute error, for the actual lowest Friedrichs mode. -/
theorem DuhamelWords.actual_ground_sewn_cutoff_limit
    (hall : W.allEnds.Perm ((Finset.univ : Finset (End I H)).toList))
    (a : OSFourSpace) (ha : a∉NormalReciprocalLattice b)
    (ext : H → NormalReciprocalLattice b) (hext : H → UnitVector OSFourSpace)
    (u v : Fin I → UnitVector OSFourSpace)
    {d : ℝ} (hd : 1<d) (J : UV.HeatLinkGround.Charge)
    (hcrit : 6 < d-1 ∨ (d-1=6 ∧ 3*torusVolume b/(16*π^3)<2*UV.HeatLinkGround.charge J/(d-1))) :
    let f := (UV.HeatLinkGround.lowest hd J).u
    let Z := ∫ r in Ioc 0 1,weighted (freeLog (basisTrace b a)) f 0 r
    let F := fun z : ℝ × Samples I L b W.SimplexSpace => (weighted (freeLog (basisTrace b a)) f 0 z.1 *
      W.sewnCoefficient a ext hext z.2.2.1 u v z.1 z.2.2.2 (W.simplexFractions z.2.1)) / Z
    Tendsto (fun N => ∫ z, |({x | retained (W.routing a ha ext u v) N x}.indicator F z)-F z|
      ∂graphLaw I L b W.simplexMeasure) atTop (𝓝 0) := by
  intro f Z F
  apply absolute_cutoff_limit (W.routing a ha ext u v) _ F
    (W.actual_ground_sewn_integrable hall a ha ext hext u v hd J hcrit).2.2
  intro z j hj
  simp only [F,W.sewn_zero_photon hall a ha ext hext z.2.2.1 u v z.1 z.2.2.2
    (W.simplexFractions z.2.1) j hj,mul_zero,zero_div]

end UV.MarkedRoot.OrderedAction
