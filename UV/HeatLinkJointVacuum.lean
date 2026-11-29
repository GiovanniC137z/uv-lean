import UV.HeatLinkBackgroundLaw
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Integrability of the actual mass-normalized chiral partition against
the radial ground-state law and a probability law on sampled backgrounds. -/

noncomputable section
open Real MeasureTheory Set UV.SectorPlane UV.HeatLinkDeterminant UV.HeatLinkGround
open scoped ComplexInnerProductSpace ENNReal
attribute [local instance] Measure.Subtype.measureSpace
namespace UV.HeatLinkMarks

theorem chiral_index_countable {I : Type} {b : NormalReciprocalBasis} (d : HilbertBasis I ℂ (ChiralSpace b)) : Countable I := by
  classical
  letI : Fact ((2:ℝ≥0∞)≠∞) := ⟨by norm_num⟩
  letI : SecondCountableTopology (ChiralSpace b) := inferInstanceAs (SecondCountableTopology (Lp ℂ 2 (chiralVolume b)))
  let B := fun i => Metric.ball (d i) (1/2)
  have h : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hnorm := norm_sub_sq (𝕜 := ℂ) (d i) (d j)
    rw [d.orthonormal.norm_eq_one i,d.orthonormal.norm_eq_one j,d.orthonormal.2 hij] at hnorm
    rw [dist_eq_norm]
    norm_num at hnorm
    nlinarith [norm_nonneg (d i-d j)]
  exact h.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))

abbrev DepthPoint := Ioc (0:ℝ) 1

instance : IsFiniteMeasure (volume : Measure DepthPoint) where
  measure_univ_lt_top := by
    change (volume.comap Subtype.val) (Set.univ : Set DepthPoint)<∞
    rw [comap_subtype_coe_apply measurableSet_Ioc,Set.image_univ,Subtype.range_val,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top

def width (α : ℝ) (r : DepthPoint) := sqrt ((r:ℝ)^α)

theorem width_pos (α : ℝ) (r : DepthPoint) : 0<width α r := sqrt_pos.mpr (rpow_pos_of_pos r.property.1 _)

theorem width_le_one {α : ℝ} (hα : 0≤α) (r : DepthPoint) : width α r≤1 := by
  simpa only [width,sqrt_one] using sqrt_le_sqrt (rpow_le_one r.property.1.le r.property.2 hα)

/-- The field may depend on the same depth as the Gaussian hopping width.
The probability space carries the background before depth-dependent readout. -/
theorem joint_background_vacuum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : NormalReciprocalBasis) {m α d q E : ℝ} (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q)
    (u g : ℝ → ℝ) (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r∈Ioo 0 1, 0<u r)
    (hu : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r) (hg : ∀ r∈Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (hn : (∫ r in Ioc (0:ℝ) 1, u r^2)=1)
    (hregime : 3*α<d-1 ∨ (d-1=3*α ∧ volume.real (ZSpan.fundamentalDomain b)/(32*π^2*m^2)≤2*q/(d-1)))
    (e : ℝ) (A : DepthPoint × Ω → OSFourSpace → OSFourSpace) (hA : Measurable (Function.uncurry A))
    (cA : ∀ z, Continuous (A z)) (hper : ∀ z, LatticePeriodic b (A z))
    {I : Type} [DecidableEq I] (basis : HilbertBasis I ℂ (ChiralSpace b)) :
    let Z := fun z : DepthPoint × Ω => chiralVacuum (fun i => hopping false b (width_pos α z.1) e m (cA z) (basis i))
    let F := fun z : DepthPoint × Ω => u z.1^2 * Z z
    Integrable F (volume.prod P) ∧ 1≤∫ z, F z ∂volume.prod P := by
  intro Z F
  letI : Countable I := chiral_index_countable basis
  have hs : Measurable (fun z : DepthPoint × Ω => width α z.1) := by unfold width; fun_prop
  have hZ : Measurable Z := vacuum_parameter b hs (fun z => width_pos α z.1) measurable_const m hA cA basis
  have huc' : Continuous (fun r : DepthPoint => u r) := continuousOn_iff_continuous_restrict.mp (huc.mono Ioc_subset_Icc_self)
  have hF : Measurable F := ((huc'.measurable.comp measurable_fst).pow_const 2).mul hZ
  obtain ⟨C,c,hC,hc,H⟩ := real_background_sections b
  let B := volume.real (ZSpan.fundamentalDomain b)/(32*π^2*m^2)
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨_,_,_,hi⟩ := background_radial_cap hd hq u g huc hz hp hu hg hB hC hc hregime
  let G := fun r : DepthPoint => u r^2*exp (backgroundCap α B C c r)
  have hG : Integrable G := (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp hi
  have HZ (z : DepthPoint × Ω) : 1≤Z z ∧ Z z≤exp (backgroundCap α B C c z.1) := by
    obtain ⟨h₁,h₂,_⟩ := H (width_pos α z.1) (width_le_one hα.le z.1) hm e (cA z) (hper z) basis basis
    exact ⟨h₁,h₂.trans_eq (congrArg exp (cap_matches_width z.1.property.1))⟩
  have hl (z : DepthPoint × Ω) : u z.1^2≤F z := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (HZ z).1 (sq_nonneg (u z.1))
  have hI : Integrable F (volume.prod P) := (hG.comp_fst P).mono' hF.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg ((sq_nonneg _).trans (hl z))]
    exact mul_le_mul_of_nonneg_left (HZ z).2 (sq_nonneg _))
  have huI : Integrable (fun r : DepthPoint => u r^2) := (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp
    ((huc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hlow := integral_mono (huI.comp_fst P) hI hl
  rw [integral_fun_fst (μ := volume) (ν := P) (fun r : DepthPoint => u r^2),integral_subtype measurableSet_Ioc (fun r => u r^2),hn] at hlow
  exact ⟨hI,by simpa using hlow⟩

end UV.HeatLinkMarks
