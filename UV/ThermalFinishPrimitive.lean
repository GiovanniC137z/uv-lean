import UV.ContinueTwoBandSwitchedMeasurable

/-! A temporal white-noise field has no point values. Its interval readout
is a difference of values of a primitive. Use that primitive directly,
without evaluating a distribution at an endpoint or differentiating its
primitive. The transverse field and the primitive need only be measurable. -/

noncomputable section

open MeasureTheory Filter Set
open scoped ComplexConjugate
namespace UV.SectorPlane.Instantaneous

/-- Vertical transport at the spatial position of the onsite inverse. -/
def phase (P : TwoBandPoint → ℝ) (q : ℝ) (x y : TwoBandPoint) : ℂ :=
  Complex.exp (-Complex.I*(q:ℂ)*((P x - P (y.1,x.2) : ℝ):ℂ))

theorem phase_unit (P : TwoBandPoint → ℝ) (q : ℝ) (x y : TwoBandPoint) :
    ‖phase P q x y‖ = 1 := by simp [phase,Complex.norm_exp,Complex.mul_re]

theorem phase_regular (φ : TwoBandPoint → ℝ) (q : ℝ) (x y : TwoBandPoint) :
    phase (fun p => ∫ t in (0:ℝ)..p.1, φ (t,p.2)) q x y =
      twoBandOnsiteTransport φ q x.1 y.1 x.2 := rfl

def edge (o : Bool) (A : TwoBandPoint → Spatial →L[ℝ] ℝ) (P : TwoBandPoint → ℝ)
    (m q g σ L₁ L₂ L₃ : ℝ) (x y : TwoBandPoint) : ℂ :=
  phase P q x y * twoBandSlabHopKernel o A 0 m q g σ L₁ L₂ L₃ x y

theorem edge_regular (o : Bool) (A : TwoBandPoint → Spatial →L[ℝ] ℝ) (φ : TwoBandPoint → ℝ)
    (m q g σ L₁ L₂ L₃ : ℝ) (x y : TwoBandPoint) :
    edge o A (fun p => ∫ t in (0:ℝ)..p.1, φ (t,p.2)) m q g σ L₁ L₂ L₃ x y =
      twoBandSlabHopKernel o A φ m q g σ L₁ L₂ L₃ x y := by
  have hz : twoBandOnsiteTransport 0 q x.1 y.1 x.2 = 1 := by
    rw [twoBand_onsite_transport_integral (φ:=0) continuous_const]
    simp
  unfold edge twoBandSlabHopKernel
  split_ifs <;> simp only [twoBandDirectedSlabHop,hz,phase_regular] <;> ring

variable {Y : Type*} [MeasurableSpace Y]

theorem edge_parameter (o : Bool)
    {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable (Function.uncurry A))
    {P : Y → TwoBandPoint → ℝ} (hP : Measurable (Function.uncurry P))
    {σ : Y → ℝ} (hσ : Measurable σ) (hpos : ∀ u, 0 < σ u) {x y : Y → TwoBandPoint}
    (hx : Measurable x) (hy : Measurable y) (m q g : ℝ)
    {L₁ L₂ L₃ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    Measurable (fun u => edge o (A u) (P u) m q g (σ u) L₁ L₂ L₃ (x u) (y u)) := by
  have h1 : Measurable (fun u => P u (x u)) := hP.comp (measurable_id.prodMk hx)
  have h2 : Measurable (fun u => P u ((y u).1,(x u).2)) :=
    hP.comp (measurable_id.prodMk (hy.fst.prodMk hx.snd))
  exact (Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (h1.sub h2)))).mul
    (twoBand_slab_kernel_parameter o hA (φ:=fun _ => 0) measurable_const hσ hpos hx hy m q g h₁ h₂ h₃)

variable {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable A)
    {P : TwoBandPoint → ℝ} (hP : Measurable P) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)

def block (o : Bool) : SlabKernel.Bounded TwoBandPoint where
  val := edge o A P m q g σ L₁ L₂ L₃
  measurable := edge_parameter o (A:=fun _ => A) (hA.comp measurable_snd)
    (P:=fun _ => P) (hP.comp measurable_snd) measurable_const (fun _ => hσ)
    measurable_fst measurable_snd m q g h₁ h₂ h₃
  bound := (twoBand_slab_hop_bound o A 0 hm q g hσ h₁ h₂ h₃).choose
  nonneg := (twoBand_slab_hop_bound o A 0 hm q g hσ h₁ h₂ h₃).choose_spec.1
  bounded x y := by
    rw [edge,norm_mul,phase_unit,one_mul]
    exact (twoBand_slab_hop_bound o A 0 hm q g hσ h₁ h₂ h₃).choose_spec.2 x y

private theorem free_hop (t : ℝ) (x y : Spatial) :
    ‖twoBandPeriodizedHop 0 0 g σ L₁ L₂ L₃ t x y‖ =
      |g| * twoBandHeatEnvelope σ L₁ L₂ L₃ x y := by
  have he : twoBandPeriodizedHop 0 0 g σ L₁ L₂ L₃ t x y =
      (g:ℂ)*(twoBandHeatEnvelope σ L₁ L₂ L₃ x y:ℂ) := by
    simp [twoBandPeriodizedHop,twoBandWindingHop,twoBandSpatialWilson,
      twoBandHeatEnvelope,Complex.ofReal_tsum,tsum_mul_left]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_of_nonneg (twoBand_heat_envelope_nonneg _ _ _ _ _ _)]

include hσ h₁ h₂ h₃ in
theorem edge_free_bound (o : Bool) (x y : TwoBandPoint) :
    ‖edge o A P m q g σ L₁ L₂ L₃ x y‖ ≤
      ‖twoBandSlabHopKernel o 0 0 m 0 g σ L₁ L₂ L₃ x y‖ := by
  rw [edge,norm_mul,phase_unit,one_mul]
  unfold twoBandSlabHopKernel
  split_ifs
  · simp only [twoBandDirectedSlabHop,norm_mul,twoBand_onsite_transport_unit]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs <;> simp only [Complex.norm_conj,free_hop] <;>
      exact twoBand_periodized_hop_envelope A q g hσ h₁ h₂ h₃ _ _ _
  · exact le_rfl

include hA hP hσ h₁ h₂ h₃ in
theorem schur_budget (o : Bool) (T : ℝ) (hm' : 0 < m) :
    let μ := twoBandSlabMeasure T L₁ L₂ L₃
    let K := block hA hP hm'.le q g hσ h₁ h₂ h₃ o
    (∀ x, (∫ y, ‖K.val x y‖ ∂μ) ≤ |g|/m) ∧ (∀ y, (∫ x, ‖K.val x y‖ ∂μ) ≤ |g|/m) := by
  intro μ K
  let F := twoBandBoundedSlabHop o (A:=0) continuous_const (φ:=0) continuous_const hm'.le 0 g hσ h₁ h₂ h₃
  obtain ⟨hr,hc⟩ := twoBand_slab_operator_schur_budget o T (A:=0) continuous_const (φ:=0)
    continuous_const hm' 0 g hσ h₁ h₂ h₃
  have he (x y) : ‖K.val x y‖ ≤ ‖F.val x y‖ := edge_free_bound q g hσ h₁ h₂ h₃ o x y
  constructor
  · intro x
    apply le_trans _ (hr x)
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (Integrable.of_bound ((F.measurable.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable)
        F.bound (ae_of_all _ fun y => by simpa using F.bounded x y))
      (ae_of_all _ fun y => he x y)
  · intro y
    apply le_trans _ (hc y)
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (Integrable.of_bound ((F.measurable.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable)
        F.bound (ae_of_all _ fun x => by simpa using F.bounded x y))
      (ae_of_all _ fun x => he x y)

end UV.SectorPlane.Instantaneous
