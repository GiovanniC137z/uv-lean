import UV.HeatLinkBackgroundLaw
import UV.ContinueRelativeSpectralResolvent

/-! Massive inversion and open determinant minors on the full complex
four-component L² space of the same Wilson period cell. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane
open scoped ComplexInnerProductSpace ComplexConjugate NNReal
namespace UV.HeatLinkMarks

abbrev SpinPoint := OSFourSpace × Fin 4
def spinVolume (b : NormalReciprocalBasis) := (cellVolume b).prod (Measure.count : Measure (Fin 4))
instance (b : NormalReciprocalBasis) : IsFiniteMeasure (spinVolume b) :=
  inferInstanceAs (IsFiniteMeasure ((cellVolume b).prod (Measure.count : Measure (Fin 4))))
abbrev SpinSpace (b : NormalReciprocalBasis) := Lp ℂ 2 (spinVolume b)

private theorem full_entry_measurable (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ)
    (e : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) :
    Measurable (fun p : SpinPoint × SpinPoint => endpointSpin b σ e A p.1.1 p.2.1 (p.1.2,p.2.2)) := by
  let f := fun p : (OSFourSpace × OSFourSpace) × (Fin 4 × Fin 4) => endpointSpin b σ e A p.1.1 p.1.2 p.2
  have h : Measurable f := measurable_from_prod_countable_left (f := f) (fun ij =>
    endpoint_entry_measurable b hσ e hA ij.1 ij.2)
  let g := fun p : SpinPoint × SpinPoint => ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have hg : Measurable g := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd)
  exact Measurable.comp (g := f) (f := g) h hg

def fullKernel (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) : SlabKernel.Bounded SpinPoint where
  val x y := endpointSpin b σ e A x.1 y.1 (x.2,y.2)
  measurable := full_entry_measurable b hσ e hA
  bound := (endpoint_entry_bound b hσ).choose
  nonneg := (endpoint_entry_bound b hσ).choose_spec.1
  bounded x y := (endpoint_entry_bound b hσ).choose_spec.2 e A x.1 y.1 x.2 y.2

def fullHop (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) : SpinSpace b →L[ℂ] SpinSpace b :=
  SlabKernel.operator (spinVolume b) (fullKernel b hσ e hA)

theorem full_skew {b : NormalReciprocalBasis} {σ : ℝ} (hσ : 0<σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (hper : LatticePeriodic b A) :
    (fullHop b hσ e hA).adjoint= -fullHop b hσ e hA := by
  let μ := spinVolume b
  let K := fullKernel b hσ e hA
  have ht (x y : SpinPoint) : (SlabKernel.transposeConj K).val x y= -K.val x y := endpoint_skew hper hσ e x.1 y.1 x.2 y.2
  have hd (f : SpinSpace b) : SlabKernel.operator μ (SlabKernel.transposeConj K) f = -SlabKernel.operator μ K f := by
    apply Lp.ext
    filter_upwards [SlabKernel.operator_coe μ (SlabKernel.transposeConj K) f,SlabKernel.operator_coe μ K f,
      Lp.coeFn_neg (SlabKernel.operator μ K f)] with x hx hy hz
    simp only [hx,hz,Pi.neg_apply,hy,ht,neg_mul,integral_neg]
  apply ContinuousLinearMap.ext; intro f; apply ext_inner_right ℂ; intro g
  change ⟪(SlabKernel.operator μ K).adjoint f,g⟫=⟪-SlabKernel.operator μ K f,g⟫
  rw [ContinuousLinearMap.adjoint_inner_left,SlabKernel.operator_transpose_pair μ K,hd]

section Inverse
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def massShift (m : ℝ) (T : H →L[ℂ] H) := (m:ℂ) • ContinuousLinearMap.id ℂ H + T

theorem mass_lower {m : ℝ} (hm : 0<m) {T : H →L[ℂ] H} (hT : T.adjoint= -T) (v : H) :
    ‖v‖ ≤ ‖massShift m T v‖/m := by
  have h := T.adjoint_inner_left v v
  rw [hT,ContinuousLinearMap.neg_apply,inner_neg_left] at h
  have h' := congrArg Complex.re h
  simp only [Complex.neg_re] at h'
  have he : (inner ℂ (T v) v).re=(inner ℂ v (T v)).re := inner_re_symm (𝕜 := ℂ) (T v) v
  have hdiag : (inner ℂ v (T v)).re=0 := by linarith only [he,h']
  exact RelativeSpectrum.skew_shift_resolvent_bound (z := v) (w := T v) hm rfl hdiag

theorem massive_bijective {m : ℝ} (hm : 0<m) {T : H →L[ℂ] H} (hT : T.adjoint= -T) :
    Function.Bijective (massShift m T) := by
  let D := massShift m T
  let c : ℝ≥0 := ⟨m⁻¹,inv_nonneg.mpr hm.le⟩
  have hL {U : H →L[ℂ] H} (hU : U.adjoint= -U) : AntilipschitzWith c (massShift m U) :=
    (massShift m U).antilipschitz_of_bound (fun v => by simpa only [c,NNReal.coe_mk,div_eq_inv_mul] using mass_lower hm hU v)
  have hc := hL hT
  have hclosed : IsClosed (LinearMap.range D : Set H) := hc.isClosed_range D.uniformContinuous
  letI : CompleteSpace (LinearMap.range D) := hclosed.completeSpace_coe
  have he : D.adjoint=massShift m (-T) := by
    simp only [D,massShift,map_add,map_smulₛₗ,Complex.conj_ofReal,ContinuousLinearMap.adjoint_id,hT]
  have hi : Function.Injective D.adjoint := he ▸ (hL (U := -T) (by rw [map_neg,hT])).injective
  refine ⟨hc.injective,LinearMap.range_eq_top.mp ?_⟩
  rw [←Submodule.orthogonal_eq_bot_iff,D.orthogonal_range]
  exact LinearMap.ker_eq_bot.mpr hi

def massiveInverse {m : ℝ} (hm : 0<m) {T : H →L[ℂ] H} (hT : T.adjoint= -T) : H →L[ℂ] H :=
  let h := massive_bijective hm hT
  (ContinuousLinearEquiv.ofBijective (massShift m T) (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)).symm.toContinuousLinearMap

theorem inverse_identities {m : ℝ} (hm : 0<m) {T : H →L[ℂ] H} (hT : T.adjoint= -T) (v : H) :
    massiveInverse hm hT (massShift m T v)=v ∧ massShift m T (massiveInverse hm hT v)=v := by
  exact ⟨ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ v,ContinuousLinearEquiv.ofBijective_apply_symm_apply _ _ _ v⟩

theorem inverse_bound {m : ℝ} (hm : 0<m) {T : H →L[ℂ] H} (hT : T.adjoint= -T) :
    ‖massiveInverse hm hT‖≤m⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le); intro v
  simpa only [(inverse_identities hm hT v).2,div_eq_inv_mul] using mass_lower hm hT (massiveInverse hm hT v)

end Inverse

/-- The finite Grassmann minor uses the actual inverse and arbitrary L²
waves at its external slots. The bound is uniform in width, background and charge. -/
theorem open_minor_bound {b : NormalReciprocalBasis} {σ m : ℝ} (hσ : 0<σ) (hm : 0<m)
    (e : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (hper : LatticePeriodic b A)
    {n : ℕ} (v w : Fin n → SpinSpace b) :
    let R := massiveInverse hm (full_skew hσ e hA hper)
    ‖Matrix.det (fun i j => inner ℂ (v i) (R (w j)))‖ ≤ ∏ i, (‖v i‖*(m⁻¹*‖w i‖)) := by
  intro R
  apply (schur_mixed_gram_bound v (fun i => R (w i))).trans
  apply Finset.prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro i _
  exact mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_right (inverse_bound hm _) (norm_nonneg _))) (norm_nonneg _)

end UV.HeatLinkMarks
