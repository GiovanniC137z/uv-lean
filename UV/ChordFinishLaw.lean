import UV.ChordFinishNuclear
import UV.HeatLinkMaxwellVacuum

/-! Jointly measurable ordinary, unweighted determinant. The same common
radial margin controls every Maxwell realization and every real charge. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open UV.ThermalPair.Duhamel UV.SectorPlane.WilsonKernel
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator ContDiff Topology
local notation "V" => OSFourSpace
variable {m σ : ℝ} {A : V → V}

attribute [local instance] Measure.Subtype.measureSpace

def chordDet (hd : ChordFrame) (hs : σ∈Ioc (0:ℝ) 1) (e m : ℝ) (hA : Continuous A) :=
  limUnder atTop (fun s : Finset TorusMode => (1+spinCut (relativeSpinMatrix hd hs e m hA) s).det)

theorem chordDet_limit (hd : ChordFrame) (hm : 0<m) (hs : σ∈Ioc (0:ℝ) 1)
    (ha : ContDiff ℝ ∞ A) (hp : LatticePeriodic (hd.basis) A) (e : ℝ) :
    Tendsto (fun s : Finset TorusMode => (1+spinCut (relativeSpinMatrix hd hs e m ha.continuous) s).det)
      atTop (𝓝 (chordDet hd hs e m ha.continuous)) := by
  obtain ⟨_,_,H⟩ := relative_chord_smooth_bound hd hm
  obtain ⟨z,hz,_⟩ := H σ hs e ha hp
  unfold chordDet
  rwa [hz.limUnder_eq]

theorem chordDet_bound (hd : ChordFrame) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ (hs : σ∈Ioc (0:ℝ) 1), ∀ e {A : V → V}
      (ha : ContDiff ℝ ∞ A), LatticePeriodic (hd.basis) A →
        ‖chordDet hd hs e m ha.continuous‖ ≤ exp (C/σ^4) := by
  obtain ⟨C,hC,H⟩ := relative_chord_smooth_bound hd hm
  refine ⟨C,hC,fun σ hs e A ha hp => ?_⟩
  obtain ⟨z,hz,h⟩ := H σ hs e ha hp
  unfold chordDet
  rwa [hz.limUnder_eq]

theorem chordDet_measurable {Y : Type*} [MeasurableSpace Y] (hd : ChordFrame) (hm : 0<m)
    {s e : Y → ℝ} (ms : Measurable s) (hs : ∀ y, s y ∈ Ioc (0:ℝ) 1) (me : Measurable e)
    {B : Y → V → V} (hB : Measurable (Function.uncurry B)) (ha : ∀ y, ContDiff ℝ ∞ (B y))
    (hp : ∀ y, LatticePeriodic (hd.basis) (B y)) :
    Measurable (fun y => chordDet hd (hs y) (e y) m (ha y).continuous) := by
  classical
  let b := hd.basis
  let X := fun y => relativeSpinMatrix hd (hs y) (e y) m (ha y).continuous
  have endp (a : Y → ℝ) (ma : Measurable a) (i j : Fin 4) :
      Measurable (fun p : (Y × V) × V =>
        endpointSpin b (s p.1.1) (a p.1.1) (B p.1.1) p.1.2 p.2 (i,j)) :=
    endpoint_parameter (Y:=(Y × V) × V) (A:=fun p => B p.1.1) b (ms.comp measurable_fst.fst)
      (fun p => (hs p.1.1).1) (ma.comp measurable_fst.fst)
      (hB.comp (measurable_fst.fst.fst.prodMk measurable_snd)) measurable_fst.snd measurable_snd i j
  have wave k : Measurable (normalizedWave b (hd.mom k)) := by
    unfold normalizedWave phase; fun_prop
  have block (k l : TorusMode) (i j : Fin 4) :
      Measurable (fun y => relativeFourierBlock hd (hs y) (e y) (ha y).continuous k l i j) := by
    simp_rw [relative_chord_fourier_entry]
    have mk := ((endp e me i j).sub (endp _ (measurable_const (a:=(0:ℝ))) i j)).mul
      ((wave l).comp (measurable_snd (α:=Y × V)))
    exact ((Complex.continuous_conj.measurable.comp ((wave k).comp measurable_snd)).mul
      (mk.stronglyMeasurable.integral_prod_right' (ν:=cellVolume b)).measurable).stronglyMeasurable.integral_prod_right'.measurable
  have mx (k l : RelativeSpinMode) : Measurable (fun y => X y k l) := by
    unfold X relativeSpinMatrix
    simp_rw [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun j _ => (block k.2 l.2 k.1 j).mul_const _
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset TorusMode))
    (f:=fun t y => (1+spinCut (X y) t).det)
  · intro t
    simp only [Matrix.det_apply',Matrix.add_apply,spinCut]
    apply Finset.measurable_sum; intro p _
    exact measurable_const.mul (Finset.measurable_prod _ (fun j _ => measurable_const.add (mx _ _)))
  · exact tendsto_pi_nhds.mpr (fun y => chordDet_limit hd hm (hs y) (ha y) (hp y) (e y))

/-- The full nonconstant relative partition is absolutely integrable against
one radial density and any sampled harmonic background. The result includes
every fixed extra inverse moment of that same radial variable. -/
theorem relative_chord_interacting_partition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hd : ChordFrame) (hm : 0<m)
    {s : DepthPoint → ℝ} (ms : Measurable s) (hs : ∀ r, s r ∈ Ioc (0:ℝ) 1)
    {κ a : ℝ} (hκ : 0<κ) (ha : 0<a) (width : ∀ r : DepthPoint, s r^2=κ*r.val)
    {B : DepthPoint × Ω → V → V} (hB : Measurable (Function.uncurry B))
    (smooth : ∀ y, ContDiff ℝ ∞ (B y)) (hp : ∀ y, LatticePeriodic (hd.basis) (B y))
    {ρ : DepthPoint → ℝ} (mr : Measurable ρ) {K : ℝ} (cap : ∀ r : DepthPoint,
      ‖ρ r‖ ≤ K*(r.val^4*exp (-a*(r.val⁻¹)^3))) (p e : ℝ) :
    Integrable (fun y : DepthPoint × Ω =>
      (ρ y.1*y.1.val^(-p)) • chordDet hd (hs y.1) e m (smooth y).continuous) (volume.prod P) := by
  obtain ⟨C,hC,H⟩ := chordDet_bound hd hm
  have h := relative_chord_radial_margin ha (div_nonneg hC (sq_pos_of_pos hκ).le) p
  let M := fun r : DepthPoint => r.val^(4-p)*exp (-a*(r.val⁻¹)^3+(C/κ^2)*(r.val⁻¹)^2)
  have mi : Integrable M := (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp h
  have md := chordDet_measurable hd hm (ms.comp measurable_fst) (fun y => hs y.1)
    (measurable_const (a:=e)) hB smooth hp
  apply ((mi.const_mul K).comp_fst P).mono'
  · exact (((mr.mul (measurable_subtype_coe.pow_const _)).comp measurable_fst).smul md).aestronglyMeasurable
  · refine ae_of_all _ (fun y => ?_)
    let r := y.1.val
    have hr : 0<r := y.1.property.1
    have scale : C/s y.1^4=(C/κ^2)*(r⁻¹)^2 := by
      rw [show s y.1^4=(s y.1^2)^2 by ring,width,mul_pow,div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
    rw [norm_smul,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (cap y.1) (Real.rpow_nonneg hr.le _))
      (H _ (hs y.1) e (smooth y) (hp y)) (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (cap _)) (Real.rpow_nonneg hr.le _))).trans_eq
    dsimp only [Function.comp_apply,M,r] at *
    rw [scale,Real.rpow_sub hr,Real.rpow_neg hr.le,Real.rpow_ofNat,exp_add]
    ring
end UV.RelativeSoft
