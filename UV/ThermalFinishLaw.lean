import UV.ThermalFinishFourier

/-! The common Gaussian law at all positive depths and all carrier
times. Reading out equal vectors gives equal samples even on exceptional
sets. In particular all lifted spatial windings are exactly periodic. -/
noncomputable section
open MeasureTheory Set TopologicalSpace UV.WilsonCharge
open scoped RealInnerProductSpace
namespace UV.SectorPlane.Instantaneous

abbrev Sample := Forms → ℝ

def periods (δ : Fin 3 → ℝ) (i : Fin 3) := 2*Real.pi/δ i

def density (δ : Fin 3 → ℝ) :=
  (2*Real.pi * (periods δ 0 * periods δ 1 * periods δ 2))⁻¹

variable {δ : Fin 3 → ℝ} {d b : ℝ} (hd : 0 < d) (hδ : ∀ i, d ≤ δ i) (hb : 0 ≤ b)

include hd hδ in
theorem periods_pos (i) : 0 < periods δ i :=
  div_pos (by positivity) (hd.trans_le (hδ i))

include hd hδ in
theorem density_pos : 0 < density δ :=
  inv_pos.mpr (mul_pos (by positivity) (mul_pos
    (mul_pos (periods_pos hd hδ 0) (periods_pos hd hδ 1)) (periods_pos hd hδ 2)))

include hd hδ in
theorem spatial_periodic (x : Spatial) (k : OrderedHopWinding) (n : ℤ × ℤ × ℤ) :
    let L := periods δ
    let p := orderedTorusMomentum δ k
    OrderedTwoBandPath.spatialWave p (x + repairTorusMomentum (L 0) (L 1) (L 2) n) =
      OrderedTwoBandPath.spatialWave p x := by
  intro L p
  let j := k 0*n.1 + k 1*n.2.1 + k 2*n.2.2
  have hj : ⟪p,repairTorusMomentum (L 0) (L 1) (L 2) n⟫ = (j:ℝ)*(2*Real.pi) := by
    have h0 := hd.trans_le (hδ 0)
    have h1 := hd.trans_le (hδ 1)
    have h2 := hd.trans_le (hδ 2)
    simp [p,L,periods,j,orderedTorusMomentum,repairTorusMomentum,PiLp.inner_apply,Fin.sum_univ_three]
    field_simp
  simp only [OrderedTwoBandPath.spatialWave,inner_add_right,hj,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat,mul_add,Complex.exp_add]
  rw [mul_comm Complex.I ((j:ℂ)*(2*Real.pi)),mul_assoc,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem feature_periodic (i : Port) (r : Depth) (t : ℝ) (x : Spatial) (n : ℤ × ℤ × ℤ) :
    let L := periods δ
    feature hd hδ hb i (r,t,x+repairTorusMomentum (L 0) (L 1) (L 2) n) =
      feature hd hδ hb i (r,t,x) := by
  intro L
  ext j : 1
  refine MemLp.toLp_congr (raw_mem hd hδ hb i j _) (raw_mem hd hδ hb i j _) ?_
  apply ae_of_all
  intro w
  simp only [raw,L,spatial_periodic hd hδ x w.1 n]

/-- All finite point readings have the specified joint law, including
repetitions, repeated visits to a common depth and mixed scalar and
transverse observations. -/
structure ElectricLaw (hd : 0 < d) (hδ : ∀ i, d ≤ δ i) (hb : 0 ≤ b) where
  ν : Measure Sample
  probability : IsProbabilityMeasure ν
  Z : Port → Site → Sample → ℝ
  measurable : ∀ i, Measurable (Function.uncurry (Z i))
  periodic : ∀ i r t x n z, let L := periods δ
    Z i (r,t,x+repairTorusMomentum (L 0) (L 1) (L 2) n) z = Z i (r,t,x) z
  marginal : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι → Port) (s : ι → Site),
    ν.map (fun z a => Z (i a) (s a) z) =
      (formCovariance Forms).law (fun a => feature hd hδ hb (i a) (s a))

attribute [instance] ElectricLaw.probability

theorem electric_law : Nonempty (ElectricLaw hd hδ hb) := by
  letI : MeasurableSpace Forms := borel _
  letI : BorelSpace Forms := ⟨rfl⟩
  letI := forms_separable
  obtain ⟨ν,R,hν,hlim,hm,ha⟩ := joint_gaussian_readout (id : Forms → Forms) stronglyMeasurable_id
  let Z := fun i s => R (feature hd hδ hb i s)
  refine ⟨⟨ν,hν,Z,?_,?_,?_⟩⟩
  · intro i
    exact hm.comp (((feature_measurable hd hδ hb i).measurable.comp measurable_fst).prodMk measurable_snd)
  · intro i r t x n z L
    dsimp only [Z,L]
    rw [feature_periodic hd hδ hb]
  · intro ι hi hd' i s
    refine (Measure.map_congr ?_).trans
      (osPositiveGaussian_projection (formCovariance Forms) ν hlim (fun a => feature hd hδ hb (i a) (s a)))
    filter_upwards [ae_all_iff.mpr (fun a => ha (feature hd hδ hb (i a) (s a)))] with z hz
    exact funext hz

end UV.SectorPlane.Instantaneous
