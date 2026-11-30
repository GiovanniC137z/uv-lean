import UV.MarkedRootHessian

/-! The product integrand of one component of a marked vector or ghost
word, with the physical Fourier linear and contact symbols on its slots.
The ordered heat weights and every photon share one radial draw. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
namespace UV.MarkedRoot

variable {I L : ℕ} {b : NormalReciprocalBasis}

/-- One term in the finite vector/ghost component expansion. Momenta at
linear marks can be external or internal, with either incidence sign. -/
structure Marks (R : RootRouting I L b) where
  quadratic : Fin L → ℕ
  order_eq : ∀ i,R.timePower i=R.linearMarks i+quadratic i
  vector : Fin L → Bool
  segment : ∀ i, Fin (R.linearMarks i) → Fin (R.segments i+1)
  linearSlots : ∀ i, Fin (R.linearMarks i) → Option (Fin 4) × Option (Fin 4)
  linearPolarization : ∀ i, Fin (R.linearMarks i) → UnitVector OSFourSpace
  momentum : ∀ i, Fin (R.linearMarks i) → (Fin I → NormalReciprocalLattice b) → OSFourSpace
  momentum_le : ∀ i h p, ‖momentum i h p‖≤R.transfer p
  contactSlots : ∀ i, Fin (quadratic i) → Option (Fin 4) × Option (Fin 4)
  firstPolarization : ∀ i, Fin (quadratic i) → UnitVector OSFourSpace
  secondPolarization : ∀ i, Fin (quadratic i) → UnitVector OSFourSpace

variable {R : RootRouting I L b}

def Marks.vertex (M : Marks R) (p : Fin I → NormalReciprocalLattice b) (i : Fin L) (k : NormalReciprocalLattice b) :=
  (∏ h,linearEntry (M.vector i) (M.linearSlots i h).1 (M.linearSlots i h).2
    (k+R.holonomy i+R.shift i p (M.segment i h)) (M.momentum i h p) (M.linearPolarization i h)) *
  ∏ h,contactEntry (M.contactSlots i h).1 (M.contactSlots i h).2 (M.firstPolarization i h) (M.secondPolarization i h)

def Marks.vertexConstant (M : Marks R) (i : Fin L) :=
  (7+2*‖R.holonomy i‖)^R.linearMarks i * 2^M.quadratic i

theorem Marks.vertex_bound (M : Marks R) (p : Fin I → NormalReciprocalLattice b) (i : Fin L) (k : NormalReciprocalLattice b) :
    |M.vertex p i k| ≤ M.vertexConstant i*(1+R.transfer p+‖(k:OSFourSpace)‖)^(R.linearMarks i) := by
  unfold Marks.vertex
  simp only [abs_mul,Finset.abs_prod]
  have hP : 0≤R.transfer p := add_nonneg R.external_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun j _ => abs_nonneg _) (fun j _ => linear_entry_bound (M.vector i) (M.linearSlots i j).1 (M.linearSlots i j).2
      k (R.holonomy i) (R.shift i p (M.segment i j)) (M.momentum i j p) (M.linearPolarization i j)
      (R.shift_le i p _) (M.momentum_le i j p))
  have h' := Finset.prod_le_prod (s := Finset.univ) (fun j _ => abs_nonneg _) (fun j _ =>
    contact_entry_bound (M.contactSlots i j).1 (M.contactSlots i j).2 (M.firstPolarization i j) (M.secondPolarization i j))
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h h'
  apply (mul_le_mul h h' (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq
  unfold vertexConstant RootRouting.transfer; rw [mul_pow]; ring

/-- Signed amplitude before the common scalar vacuum factor. -/
def Marks.amplitude (M : Marks R) (r : ℝ) (p : Fin I → NormalReciprocalLattice b)
    (z : Fin L → NormalReciprocalLattice b × ℝ) (w : (i : Fin L) → Fin (R.segments i+1) → ℝ) :=
  (∏ j,sewnPhoton r (R.incoming j) (R.outgoing j) (p j)) *
  ∏ i,M.vertex p i (z i).1 * wordHeat (R.timePower i) r (z i).2 (wordEnergy (w i) (R.shift i p) (R.holonomy i) (z i).1)

theorem Marks.amplitude_bound (M : Marks R) (r : ℝ) (p : Fin I → NormalReciprocalLattice b)
    (z : Fin L → NormalReciprocalLattice b × ℝ) (ht : ∀ i,0<(z i).2) (w : (i : Fin L) → Fin (R.segments i+1) → ℝ) :
    |M.amplitude r p z w| ≤ (∏ i,M.vertexConstant i)*R.rawBudget r p z w := by
  let heat := fun i => wordHeat (R.timePower i) r (z i).2 (wordEnergy (w i) (R.shift i p) (R.holonomy i) (z i).1)
  have hp (i) : 0≤heat i := by dsimp [heat,wordHeat]; have := ht i; positivity
  have h := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => mul_nonneg (abs_nonneg _) (hp i)) (fun i _ => mul_le_mul_of_nonneg_right (M.vertex_bound p i (z i).1) (hp i))
  unfold Marks.amplitude RootRouting.rawBudget
  simp only [abs_mul,Finset.abs_prod]
  change (∏ j,|sewnPhoton r (R.incoming j) (R.outgoing j) (p j)|)*(∏ i,|M.vertex p i (z i).1| * |heat i|) ≤ _
  simp_rw [abs_of_nonneg (hp _)]
  apply (mul_le_mul_of_nonneg_left h (Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans_eq
  simp only [Finset.prod_mul_distrib]; ring

theorem free_log_measurable {H : ℝ → ℝ} (hH : Measurable H) : Measurable (freeLog H) := by
  have hm : Measurable (fun z : ℝ × ℝ => exp (-z.1^2/z.2)*H z.2/z.2^2) := by fun_prop
  exact measurable_const.mul (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))).measurable

set_option maxHeartbeats 600000 in
/-- Measurability of the fully assembled integrand, including independent
proper times and arbitrary jointly measurable simplex fractions. -/
theorem Marks.measurable_amplitude {X : Type*} [MeasurableSpace X] (M : Marks R)
    (w : X → (i : Fin L) → Fin (R.segments i+1) → ℝ) (hw : ∀ i j,Measurable fun x => w x i j) :
    Measurable fun z : ℝ × Samples I L b X => M.amplitude z.1 z.2.2.1 z.2.2.2 (w z.2.1) := by
  haveI : Countable (NormalReciprocalLattice b) := inferInstanceAs (Countable (Submodule.span ℤ (Set.range (fun i : Fin 4 => b i))))
  let Z := ℝ × Samples I L b X
  let p := fun z : Z => z.2.2.1
  let v := fun z : Z => z.2.2.2
  have hP : Measurable p := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hv : Measurable v := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have ht (i) : Measurable (fun z : Z => (v z i).2) := measurable_snd.comp ((measurable_pi_apply i).comp hv)
  have hk (i) : Measurable (fun z : Z => (v z i).1) := measurable_fst.comp ((measurable_pi_apply i).comp hv)
  have hph (j) : Measurable (fun z : Z => sewnPhoton z.1 (R.incoming j) (R.outgoing j) (p z j)) := by
    let k := fun z : Z => ((p z j):OSFourSpace)
    have hm : Measurable k := measurable_subtype_coe.comp ((measurable_pi_apply j).comp hP)
    unfold sewnPhoton HeatLinkMarks.photon
    apply ((wilson_transverse_entry_measurable ..).comp hm).mul
    change Measurable (fun z : Z => exp (-(2*z.1*‖k z‖))/‖k z‖^2); fun_prop
  have hcell (i : Fin L) (j : Fin (R.segments i+1)) : Measurable (fun z : Z =>
      ‖((v z i).1:OSFourSpace)+R.holonomy i+R.shift i (p z) j‖^2) := by
    have HS : Measurable (fun q => R.shift i q j) := measurable_of_countable _
    exact (((measurable_subtype_coe.comp (hk i)).add_const (R.holonomy i)).add (HS.comp hP)).norm.pow_const 2
  have hq (i : Fin L) : Measurable (fun z : Z => wordEnergy (w z.2.1 i) (R.shift i (p z)) (R.holonomy i) (v z i).1) :=
    Finset.measurable_sum Finset.univ fun j _ => ((hw i j).comp (measurable_fst.comp measurable_snd)).mul (hcell i j)
  apply (Finset.measurable_prod _ (fun j _ => hph j)).mul (Finset.measurable_prod _ ?_)
  intro i _
  have hA := (measurable_of_countable (fun s : (Fin I → NormalReciprocalLattice b) × NormalReciprocalLattice b =>
    M.vertex s.1 i s.2)).comp (hP.prodMk (hk i))
  apply hA.mul
  change Measurable fun z : Z => (v z i).2^(R.timePower i)/(v z i).2^2*
    exp (-z.1^2/(v z i).2-(v z i).2*wordEnergy (w z.2.1 i) (R.shift i (p z)) (R.holonomy i) (v z i).1)
  have := ht i
  have := hq i
  fun_prop

/-- Integrability of the actual marked symbols once their shared radial
weight pays the computed inverse power. -/
theorem Marks.integrable_of_weight (M : Marks R)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → (i : Fin L) → Fin (R.segments i+1) → ℝ) (hwm : ∀ i j,Measurable fun x => w x i j)
    (hw : ∀ s i j,0≤w s i j) (hw1 : ∀ s i,∑ j,w s i j=1)
    (W u : ℝ → ℝ) (hW : Measurable W) (hu : ContinuousOn u (Icc 0 1))
    (hi : IntegrableOn (weighted W u R.costPower) (Ioc 0 1)) :
    Integrable (fun z : ℝ × Samples I L b X => weighted W u 0 z.1 *
      M.amplitude z.1 z.2.2.1 z.2.2.2 (w z.2.1)) (graphLaw I L b μ) := by
  let clamp := fun r : ℝ => max 0 (min r 1)
  have hc : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hcl (r : ℝ) : clamp r∈Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_right ..)⟩
  have heq {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) : clamp r=r := by simp [clamp,hr.1.le,hr.2]
  let f := fun r : ℝ => u (clamp r)^2*exp (W r)
  have hf : Measurable f := ((hu.comp_continuous hc hcl).measurable.pow_const 2).mul (hW.exp)
  have hid {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) : f r=weighted W u 0 r := by simp [f,heq hr,weighted]
  let A := fun z : ℝ × Samples I L b X => f z.1*M.amplitude z.1 z.2.2.1 z.2.2.2 (w z.2.1)
  let K := ∏ i,M.vertexConstant i
  have hK : 0≤K := Finset.prod_nonneg fun i _ => by dsimp [Marks.vertexConstant]; positivity
  have hm : Measurable A := (hf.comp measurable_fst).mul (M.measurable_amplitude w hwm)
  have hC := R.graph_integrable μ w hw hw1 W u hi hK
    (fun z => (A z:ℂ)) (Complex.continuous_ofReal.measurable.comp hm) (by
      intro r hr s p z ht
      change ‖((f r*M.amplitude r p z (w s):ℝ):ℂ)‖ ≤ _
      have hpos : 0≤weighted W u 0 r := mul_nonneg (sq_nonneg _) (exp_pos _).le
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,hid hr,abs_of_nonneg hpos]
      apply (mul_le_mul_of_nonneg_left (M.amplitude_bound r p z ht (w s)) hpos).trans_eq
      change weighted W u 0 r*(K*_)=K*weighted W u 0 r*_
      ring)
  apply hC.re.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
  change f z.1*_ = weighted W u 0 z.1*_
  rw [hid hz]

/-- The signed product made out of the actual Fourier vertices is absolutely
integrable. The hypothesis on the radius is the vacuum threshold, and the
only law on the simplex fractions is their joint probability law. -/
theorem marked_amplitude_integrable {D θ : Fin 4 → ℝ} (hD : ∀ i,0<D i)
    {R : RootRouting I L (reciprocalBasis D hD)} (M : Marks R)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → (i : Fin L) → Fin (R.segments i+1) → ℝ) (hwm : ∀ i j,Measurable fun x => w x i j)
    (hw : ∀ s i j,0≤w s i j) (hw1 : ∀ s i,∑ j,w s i j=1)
    {d q E : ℝ} (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hz : u 0=0)
    (hp : ∀ r∈Ioo 0 1, 0<u r) (h₁ : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r)
    (h₂ : ∀ r∈Ioo 0 1, HasDerivAt g ((UV.HeatLinkGround.potential d q r-E)*u r) r)
    (hcrit : 6<d-1 ∨ (d-1=6 ∧ (3*carrierVolume D/(16*π^3)<2*q/(d-1) ∨
      (2*q/(d-1)=3*carrierVolume D/(16*π^3) ∧ (R.costPower:ℝ)<d+1)))) :
    Integrable (fun z : ℝ × Samples I L (reciprocalBasis D hD) X =>
      weighted (freeLog (latticeTrace D θ)) u 0 z.1 * M.amplitude z.1 z.2.2.1 z.2.2.2 (w z.2.1))
      (graphLaw I L (reciprocalBasis D hD) μ) :=
  M.integrable_of_weight μ w hwm hw hw1 _ u (free_log_measurable (lattice_trace_measurable D θ)) hu
    ((lattice_marked_threshold hD θ hd hq u g hu hz hp h₁ h₂ R.costPower).mpr hcrit)

/-- The same free vacuum has strictly positive mass whenever its
unmarked integral exists, so division by its normalization is defined. -/
theorem marked_normalization_pos {W u : ℝ → ℝ} (hu : ∀ r∈Ioo 0 1,0<u r)
    (hi : IntegrableOn (weighted W u 0) (Ioc 0 1)) : 0<∫ r in Ioc (0:ℝ) 1,weighted W u 0 r := by
  apply (integral_pos_iff_support_of_nonneg (fun r => mul_nonneg (sq_nonneg _) (exp_pos _).le) hi).mpr
  have hs : Ioo (0:ℝ) 1 ⊆ Function.support (weighted W u 0) := fun r hr =>
    (mul_pos (sq_pos_of_pos (hu r hr)) (exp_pos _)).ne'
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioc_self,Real.volume_Ioo];norm_num


end UV.MarkedRoot
