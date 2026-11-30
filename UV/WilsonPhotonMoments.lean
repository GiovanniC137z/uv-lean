import UV.WilsonPhotonLaw

/-! Real charge derivatives of the actual shared-depth Wilson interval.
The geometry and spatial readout may be correlated. Only the depth
marginal is used for the moment bound. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open scoped ENNReal NNReal Topology

theorem normalized_depth_moment {d : ℝ} (hd : 0<d) (u : ℝ) :
    ∫⁻ L : VisitDepth, ENNReal.ofReal ((L:ℝ)^u) ∂normalizedReturn d =
      (returnMass d)⁻¹ * ENNReal.ofReal (d^u/π*modifiedBesselK u (2*d)) := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (x^u)) := by fun_prop
  change (∫⁻ L : VisitDepth, (fun x : ℝ => ENNReal.ofReal (x^u)) (L:ℝ) ∂normalizedReturn d)=_
  rw [←lintegral_map hm measurable_subtype_coe,normalized_return_projection,lintegral_smul_measure,
    wilson_return_measure_moment hd,smul_eq_mul]

theorem normalized_depth_integrable {d : ℝ} (hd : 0<d) (u : ℝ) :
    Integrable (fun L : VisitDepth => (L:ℝ)^u) (normalizedReturn d) := by
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (fun L : VisitDepth => rpow_nonneg L.2.le u)),
    normalized_depth_moment hd]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (return_mass_exact hd).2.1) ENNReal.ofReal_lt_top

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def lineFeature (c : ι→ℝ) (t : ι→IntervalSlot) := ∑ i, c i • photonFeature (t i)

def lineVariance (c : ι→ℝ) (t : ι→IntervalSlot) : ℝ≥0 := ⟨‖lineFeature c t‖^2,sq_nonneg _⟩

omit [DecidableEq ι] in
theorem line_variance_gram (c : ι→ℝ) (t : ι→IntervalSlot) :
    (lineVariance c t:ℝ)=c ⬝ᵥ ((fun i j => inner ℝ (photonFeature (t i)) (photonFeature (t j))) *ᵥ c) := by
  change ‖∑ i, c i • photonFeature (t i)‖^2=_
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  simp only [real_inner_smul_left,inner_sum,real_inner_smul_right,dotProduct,mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem projected_line_law (c : ι→ℝ) (t : ι→IntervalSlot) :
    let P := (formCovariance PhotonHilbert).law (photonFeature ∘ t)
    P.map (fun x => c ⬝ᵥ x)=gaussianReal 0 (lineVariance c t) := by
  intro P
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply_real,integral_map (by fun_prop : AEMeasurable (fun x : ι→ℝ => c ⬝ᵥ x) P)
    (by fun_prop),charFun_gaussianReal]
  let D : Matrix ι ι ℝ := fun i j => inner ℝ (photonFeature (t i)) (photonFeature (t j))
  have e := MarkedPhoton.projectionLaw_characteristic _ ((formCovariance PhotonHilbert).pos
    (photonFeature ∘ t)) (u • c)
  change MarkedPhoton.photonCharacteristic P (u • c)=Complex.exp (-(((u • c) ⬝ᵥ (D *ᵥ (u • c)):ℝ):ℂ)/2) at e
  unfold MarkedPhoton.photonCharacteristic at e
  simp only [smul_dotProduct,smul_eq_mul,Complex.ofReal_mul] at e
  rw [e,D.mulVec_smul,dotProduct_smul,←line_variance_gram]
  congr 1
  simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_zero]
  ring

/-- All oriented finite sums, including repeated or coincident ports,
use the joint Gram variance of the same photon draw. -/
theorem physical_line_law {ν : Measure PhotonSample} {Z : IntervalSlot→PhotonSample→ℝ}
    (hm : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : ι→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t))
    (c : ι→ℝ) (t : ι→IntervalSlot) :
    MeasurePreserving (fun z => c ⬝ᵥ (fun i => Z (t i) z)) ν (gaussianReal 0 (lineVariance c t)) := by
  have hz : Measurable (fun z i => Z (t i) z) :=
    measurable_pi_lambda _ fun i => hm.comp (measurable_const.prodMk measurable_id)
  have hc : Measurable (fun x : ι→ℝ => c ⬝ᵥ x) := by fun_prop
  refine ⟨hc.comp hz,?_⟩
  change Measure.map ((fun x : ι→ℝ => c ⬝ᵥ x) ∘ (fun z i => Z (t i) z)) ν=_
  rw [←Measure.map_map hc hz,marg]
  exact projected_line_law c t

omit [DecidableEq ι] in
theorem shared_line_variance_bound (c : ι→ℝ) (t : ι→IntervalSlot) (L : VisitDepth)
    (same : ∀ i,(t i).2.1=L) :
    (lineVariance c t:ℝ) ≤ (∑ i,|c i|)^2*(8*312*(1+|wilsonAxisSum|))/√(L:ℝ) := by
  let C : ℝ := 8*312*(1+|wilsonAxisSum|)
  have nonneg : 0≤C/√(L:ℝ) := by dsimp [C]; positivity
  have bd (i : ι) : ‖photonFeature (t i)‖≤√(C/√(L:ℝ)) :=
    le_sqrt_of_sq_le (by simpa only [same] using interval_variance_bound (t i))
  have h : ‖lineFeature c t‖≤(∑ i,|c i|)*√(C/√(L:ℝ)) := by
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (norm_smul (c i) (photonFeature (t i))).le.trans
      (mul_le_mul_of_nonneg_left (bd i) (abs_nonneg _))
  change ‖lineFeature c t‖^2≤_
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
  rw [mul_pow,sq_sqrt nonneg]
  ring

variable {S : Type*} [MeasurableSpace S]

omit [DecidableEq ι] in
theorem shared_line_std_moment {d : ℝ} (hd : 0<d) {μ : Measure S}
    (L : S→VisitDepth) (depth : MeasurePreserving L μ (normalizedReturn d))
    (t : ι→S→IntervalSlot) (mt : ∀ i, Measurable (t i)) (same : ∀ i y,(t i y).2.1=L y)
    (c : ι→ℝ) {s : ℝ} (hs : 0≤s) :
    Integrable (fun y => (√(lineVariance c (fun i => t i y):ℝ))^s) μ := by
  let C := (∑ i,|c i|)^2*(8*312*(1+|wilsonAxisSum|))
  have hc : 0≤C := by dsimp [C]; positivity
  have vm : Measurable (fun y => ‖lineFeature c (fun i => t i y)‖^2) := by
    apply Measurable.pow_const
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.norm
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (photon_feature_strong.comp_measurable (mt i)).const_smul (c i)
  have h := (depth.integrable_comp_of_integrable (normalized_depth_integrable hd (-s/4))).const_mul (C^(s/2))
  apply h.mono' ((continuous_sqrt.measurable.comp vm).pow_const _).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  let v := (lineVariance c (fun i => t i y):ℝ)
  have hv : 0≤v := (lineVariance c _).coe_nonneg
  have hL : 0≤(L y:ℝ) := (L y).2.le
  change ‖(√v)^s‖≤C^(s/2)*(L y:ℝ)^(-s/4)
  rw [Real.norm_of_nonneg (rpow_nonneg (sqrt_nonneg _) _),sqrt_eq_rpow,←rpow_mul hv]
  have bd : v ≤ C/√(L y:ℝ) := shared_line_variance_bound c _ _ (fun i => same i y)
  rw [show (1/(2:ℝ))*s=s/2 by ring]
  apply (rpow_le_rpow hv bd (by positivity : 0≤s/2)).trans_eq
  rw [div_rpow hc (sqrt_nonneg _) _,sqrt_eq_rpow,←rpow_mul hL,div_eq_mul_inv,←rpow_neg hL]
  congr 2
  ring

/-- All absolute moments of any finite real linear combination of the
actual interval readouts survive mixing over a single normalized return.
Coefficients may have either orientation and the slots may coincide. -/
theorem shared_line_moments {d : ℝ} (hd : 0<d) {μ : Measure S} {ν : Measure PhotonSample}
    [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hm : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : ι→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t))
    (L : S→VisitDepth) (depth : MeasurePreserving L μ (normalizedReturn d))
    (t : ι→S→IntervalSlot) (mt : ∀ i,Measurable (t i)) (same : ∀ i y,(t i y).2.1=L y)
    (c : ι→ℝ) {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠∞) (n : ℕ) :
    MemLp (fun z : S×PhotonSample => |c ⬝ᵥ (fun i => Z (t i z.1) z.2)|^n) p (μ.prod ν) := by
  let X (z : S×PhotonSample) := c ⬝ᵥ (fun i => Z (t i z.1) z.2)
  have hX : Measurable X := (show Measurable (fun x : ι→ℝ => c ⬝ᵥ x) by fun_prop).comp
    (measurable_pi_lambda _ fun i => hm.comp (((mt i).comp measurable_fst).prodMk measurable_snd))
  apply mixed_interval_moments hX (fun y => lineVariance c (fun i => t i y))
    (.of_forall (fun y => physical_line_law hm marg c (fun i => t i y))) hp _ n
  intro j
  exact shared_line_std_moment hd L depth t mt same c (by positivity)

end UV.WilsonCharge
