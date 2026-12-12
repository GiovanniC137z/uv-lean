import UV.ChordFlatPhoton

/-! Pull back the normalized Haar expansion through the reciprocal adjoint.
Only the argument is reparametrized. Polarizations are physical unit vectors. -/
noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

def term (r : ℝ) (u : UnitVector OSFourSpace) (X : Sample) (k : MeanZeroMode) : ContinuousField :=
  read D r u X k • realTorusMode k

def component (r : ℝ) (u : UnitVector OSFourSpace) (X : Sample) : ContinuousField := ∑' k, term D r u X k

theorem term_summable {r : ℝ} (hr : 0<r) (u : UnitVector OSFourSpace) (X : Sample) :
    Summable (fun k => ‖term D r u X k‖) := by
  apply (cost D hr u X 0).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [term,norm_smul,Real.norm_eq_abs,pow_zero,one_mul,mul_comm (sqrt 2)]
  exact mul_le_mul_of_nonneg_left (realTorusMode_norm_bound k) (abs_nonneg _)

theorem component_mode {r : ℝ} (hr : 0<r) (u : UnitVector OSFourSpace) (X : Sample) (k : MeanZeroMode) :
    fourierHaarReadout k (component D r u X)=read D r u X k := by
  classical
  rw [component,(fourierHaarReadout k).map_tsum (term_summable D hr u X).of_norm]
  simp only [term,map_smul, fourierHaarReadout_realTorusMode,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [tsum_eq_single k (fun l hl => if_neg (Ne.symm hl)),if_pos rfl]

theorem component_on_cover {r : ℝ} (hr : 0<r) (u : UnitVector OSFourSpace) (X : Sample) (x : OSFourSpace) :
    component D r u X (coverPoint x) = ∑' k, read D r u X k • modeOnCover k x := by
  have h := (ContinuousMap.evalCLM ℝ (coverPoint x)).map_tsum (term_summable D hr u X).of_norm
  change (∑' k,term D r u X k) (coverPoint x) = ∑' k, term D r u X k (coverPoint x) at h
  simpa only [component,term,ContinuousMap.smul_apply,realTorusMode_cover_eq] using h

theorem component_smooth {r : ℝ} (hr : 0<r) (u : UnitVector OSFourSpace) (X : Sample) :
    ContDiff ℝ ∞ (fun x => component D r u X (coverPoint x)) := by
  simp_rw [component_on_cover D hr]
  let c := fun k => read D r u X k
  let M := fun (q : ℕ) (k : MeanZeroMode) => sqrt 2*(latticeFrequency k^q*|c k|)
  apply contDiff_tsum (fun k => (modeOnCover_contDiff k ∞).const_smul (c k)) (v := M)
    (fun q _ => cost D hr u X q)
  intro q k x _
  rw [iteratedFDeriv_const_smul_apply' (modeOnCover_contDiff k q).contDiffAt,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (mode_derivative_norm_bound q k x) (abs_nonneg _)).trans_eq (by dsimp [M]; ring)

def chart (s r : ℝ) (X : Sample) (x : OSFourSpace) : OSFourSpace :=
  WithLp.toLp 2 (fun i => s*component D r (osAxis i) X (coverPoint x))

theorem chart_smooth (s : ℝ) {r : ℝ} (hr : 0<r) (X : Sample) : ContDiff ℝ ∞ (chart D s r X) := by
  apply (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 4 => ℝ)).comp
  exact contDiff_pi.mpr (fun i => contDiff_const.mul (component_smooth D hr (osAxis i) X))

private theorem coefficient_parameter {Y : Type*} [MeasurableSpace Y] {r : Y → ℝ} {X : Y → Sample}
    (hr : Measurable r) (hX : Measurable X) (k : MeanZeroMode) (u : UnitVector OSFourSpace) :
    Measurable (fun z => read D (r z) u (X z) k) := by
  unfold read raw compressedGaussianPhoton
  apply (Real.continuous_exp.measurable.comp (hr.neg.mul_const _)).mul
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul ((sample_meas (slot k a)).comp hX)

theorem component_parameter {Y : Type*} [MeasurableSpace Y] {r : Y → ℝ} {X : Y → Sample}
    {x : Y → OSFourSpace} (hr : Measurable r) (hp : ∀ z, 0<r z) (hX : Measurable X)
    (hx : Measurable x) (u : UnitVector OSFourSpace) :
    Measurable (fun z => component D (r z) u (X z) (coverPoint (x z))) := by
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset MeanZeroMode))
    (fun t => Finset.measurable_sum t (fun k _ => (coefficient_parameter D hr hX k u).smul
      ((modeOnCover_contDiff k 1).continuous.measurable.comp hx)))
  apply tendsto_pi_nhds.mpr; intro z
  have h := ((term_summable D (hp z) u (X z)).of_norm.hasSum).mapL (ContinuousMap.evalCLM ℝ (coverPoint (x z)))
  change HasSum (fun k => term D (r z) u (X z) k (coverPoint (x z))) (component D (r z) u (X z) (coverPoint (x z))) at h
  simpa only [term,ContinuousMap.smul_apply,realTorusMode_cover_eq] using h


def pull := ContinuousLinearMap.adjoint D.map

theorem phase (k : TorusMode) (x : V) : phaseLinear k (pull D x) = ⟪D.mom k,x⟫ := by
  change ⟪phaseVector k,ContinuousLinearMap.adjoint D.map x⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem pull_basis (i : Fin 4) : pull D (D.basis i) = periodBasis i := by
  apply ext_inner_right ℝ
  intro x
  rw [pull,ContinuousLinearMap.adjoint_inner_left,D.pair]
  simp [periodBasis,Module.Basis.unitsSMul_apply,Units.smul_def,real_inner_smul_left,
    EuclideanSpace.inner_single_left]

theorem pull_mem (w : NormalReciprocalLattice D.basis) :
    pull D w ∈ NormalReciprocalLattice periodBasis := by
  rcases w with ⟨w,hw⟩
  change pull D w ∈ NormalReciprocalLattice periodBasis
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    rw [pull_basis]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v z _ _ hv hz => rw [map_add]; exact Submodule.add_mem _ hv hz
  | smul n v _ hv => rw [map_zsmul]; exact Submodule.smul_mem _ n hv

def field (s r : ℝ) (X : Sample) (x : V) := chart D s r X (pull D x)

theorem periodic (s r : ℝ) (X : Sample) : LatticePeriodic D.basis (field D s r X) := by
  intro w x
  have h : coverPoint (pull D w + pull D x) = coverPoint (pull D x) :=
    cover_period ⟨_,pull_mem D w⟩ _
  simp only [field,chart,map_add,h]

theorem smooth (s : ℝ) {r : ℝ} (hr : 0<r) (X : Sample) : ContDiff ℝ ∞ (field D s r X) :=
  (chart_smooth D s hr X).comp (pull D).contDiff

theorem field_joint_measurable (s : ℝ) : Measurable (fun p : (DepthPoint × Sample) × OSFourSpace =>
    field D s p.1.1 p.1.2 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp
  exact measurable_pi_lambda _ fun i => (measurable_const (a := s)).mul
    (component_parameter D (measurable_subtype_coe.comp measurable_fst.fst) (fun p => p.1.1.property.1)
      measurable_fst.snd ((pull D).continuous.measurable.comp measurable_snd) (osAxis i))

end UV.RelativeSoft.FlatPhoton
