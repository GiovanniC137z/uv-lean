import UV.HeatLinkChiralCost
import UV.HeatLinkChiralDeterminant
import UV.HeatLinkBackgroundDepth

/-! Mass-normalized finite sections for the actual straight Wilson kernel
at a fixed continuous real periodic background on the four-torus. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkDeterminant
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate Topology
namespace UV.HeatLinkMarks

abbrev ChiralSpace (b : NormalReciprocalBasis) := Lp ℂ 2 (chiralVolume b)

def hopping (u : Bool) (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ)
    (e m : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) : ChiralSpace b →L[ℂ] ChiralSpace b :=
  SlabKernel.operator (chiralVolume b) (chiralKernel u b hσ e m hA)

theorem hopping_adjoints {b : NormalReciprocalBasis} {σ : ℝ} (hσ : 0<σ)
    (e m : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (hper : LatticePeriodic b A) :
    hopping true b hσ e m hA= -(hopping false b hσ e m hA).adjoint := by
  let μ := chiralVolume b
  let K := chiralKernel false b hσ e m hA
  let L := chiralKernel true b hσ e m hA
  have ht (x y : ChiralPoint) : (SlabKernel.transposeConj K).val x y = -L.val x y := by
    change conj ((m:ℂ)⁻¹*endpointSpin b σ e A y.1 x.1 (spinSlot false y.2,spinSlot true x.2)) = _
    rw [map_mul,map_inv₀,Complex.conj_ofReal,endpoint_skew hper hσ,mul_neg]; rfl
  have hd (f : ChiralSpace b) : SlabKernel.operator μ (SlabKernel.transposeConj K) f = -(SlabKernel.operator μ L f) := by
    apply Lp.ext
    filter_upwards [SlabKernel.operator_coe μ (SlabKernel.transposeConj K) f,
      SlabKernel.operator_coe μ L f,Lp.coeFn_neg (SlabKernel.operator μ L f)] with x hx hy hz
    simp only [hx,hz,Pi.neg_apply,hy,ht,neg_mul,integral_neg]
  apply ContinuousLinearMap.ext; intro f
  apply ext_inner_right ℂ; intro g
  change ⟪SlabKernel.operator μ L f,g⟫ = ⟪-((SlabKernel.operator μ K).adjoint f),g⟫
  rw [inner_neg_left,ContinuousLinearMap.adjoint_inner_left,SlabKernel.operator_transpose_pair μ K,hd,inner_neg_left,neg_neg]

private def squareOfBounded {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : SlabKernel.Bounded X) : WilsonKernel.SquareKernel X μ where
  val := K.val
  measurable := K.measurable
  square := (integrable_const (K.bound^2)).mono' (K.measurable.norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (K.bounded p.1 p.2) 2)

private theorem columns_cost {X I : Type*} [MeasurableSpace X] [Countable I] (μ : Measure X) [IsFiniteMeasure μ]
    (K : SlabKernel.Bounded X) (d : HilbertBasis I ℂ (Lp ℂ 2 μ)) :
    ENNReal.ofReal (∑' i, ‖SlabKernel.operator μ K (d i)‖^2)=
      ∫⁻ p : X × X, ‖K.val p.1 p.2‖ₑ^2 ∂μ.prod μ := by
  let S := squareOfBounded μ K
  have hOp : SlabKernel.operator μ K=WilsonKernel.operator μ S := by
    apply ContinuousLinearMap.ext; intro v; apply Lp.ext
    filter_upwards [SlabKernel.operator_coe μ K v,WilsonKernel.operator_coe μ S v] with x hx hy
    exact hx.trans hy.symm
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (SlabKernel.operator_square_columns μ K d),
    hOp,WilsonKernel.operator_hilbert_schmidt,WilsonKernel.squareMass,
    ofReal_integral_eq_lintegral_ofReal S.square (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [S,squareOfBounded,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

theorem actual_hopping_budget (b : NormalReciprocalBasis) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ {σ m : ℝ} (hσ : 0<σ), σ≤1 → 0<m → ∀ (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A), LatticePeriodic b A →
    ∀ {I : Type} [Countable I] (d : HilbertBasis I ℂ (ChiralSpace b)),
      (∑' i, ‖hopping false b hσ e m hA (d i)‖^2) ≤
        (volume.real (ZSpan.fundamentalDomain b))/(2*m^2)*(liftDiagonal σ*(1+C*exp (-c/σ^2))) := by
  obtain ⟨C,c,hC,hc,H⟩ := endpoint_hs_upper b
  refine ⟨C,c,hC,hc,?_⟩
  intro σ m hσ h₁ hm e A hA hper I _ d
  let S := ZSpan.fundamentalDomain b
  let D := liftDiagonal σ*(1+C*exp (-c/σ^2))
  have hD : 0≤D := by dsimp [D,liftDiagonal]; positivity
  let a := ∑' i, ‖hopping false b hσ e m hA (d i)‖^2
  have ha : 0≤a := tsum_nonneg (fun _ => sq_nonneg _)
  have hcost := (columns_cost (chiralVolume b) (chiralKernel false b hσ e m hA) d).trans (section_cost hσ e m hA false)
  have hbound : (2:ℝ≥0∞)*ENNReal.ofReal a ≤ ‖(m:ℂ)⁻¹‖ₑ^2 * (volume S*ENNReal.ofReal D) := by
    change 2*ENNReal.ofReal (∑' i, ‖SlabKernel.operator _ _ (d i)‖^2) ≤ _
    rw [hcost,mul_left_comm,integrated_half hσ e hA hper]
    exact mul_le_mul_left' (H σ hσ h₁ e A) _
  have hne : volume S ≠ ∞ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top hne ENNReal.ofReal_ne_top)) hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal ha,ENNReal.toReal_mul,ENNReal.toReal_pow,
    toReal_enorm,norm_inv,Complex.norm_real,Real.norm_of_nonneg hm.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hD,←measureReal_def] at hr
  change a ≤ volume.real S/(2*m^2)*D
  calc
    a ≤ ((m⁻¹)^2 * (volume.real S * D))/2 := by linarith only [hr]
    _ = _ := by ring

/-- Both finite chiral subspaces vary independently; their blocks are
the two actual endpoint operators, including the reversed Wilson chord. -/
theorem real_background_sections (b : NormalReciprocalBasis) :
    ∃ C c : ℝ, 0≤C ∧ 0<c ∧ ∀ {σ m : ℝ} (hσ : 0<σ), σ≤1 → 0<m → ∀ (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A), LatticePeriodic b A →
    ∀ {I J : Type} [DecidableEq I] [DecidableEq J] [Countable I]
      (d : HilbertBasis I ℂ (ChiralSpace b)) (d' : HilbertBasis J ℂ (ChiralSpace b)),
    let L := hopping true b hσ e m hA
    let U := hopping false b hσ e m hA
    let Z := chiralVacuum (fun i => U (d i))
    1≤Z ∧ Z≤exp (volume.real (ZSpan.fundamentalDomain b)/(2*m^2)*(liftDiagonal σ*(1+C*exp (-c/σ^2)))) ∧
      Tendsto (fun st : Finset I × Finset J =>
        (Matrix.fromBlocks 1 (schurBetween d d' st.1 st.2 L) (schurBetween d' d st.2 st.1 U) 1).det) atTop (𝓝 (Z:ℂ)) := by
  obtain ⟨C,c,hC,hc,h⟩ := actual_hopping_budget b
  refine ⟨C,c,hC,hc,?_⟩
  intro σ m hσ h₁ hm e A hA hper I J _ _ _ d d' L U Z
  obtain ⟨hZ,hmn,hlim⟩ := chiral_sections d d' U (SlabKernel.operator_square_columns _ _ _)
  refine ⟨hZ,hmn.trans (exp_le_exp.mpr (h hσ h₁ hm e hA hper d)),?_⟩
  have hLU : L= -U.adjoint := hopping_adjoints hσ e m hA hper
  rw [hLU]; exact hlim

end UV.HeatLinkMarks
