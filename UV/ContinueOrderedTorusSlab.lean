import UV.ContinueOrderedTorusAdjoint
import UV.ContinueOrderedTorusOnsite
import UV.ContinueTwoBandWilsonReversal

/-! Separate spatially local onsite and instantaneous periodic spatial
operators on the same time-slab L² space as the manuscript determinant. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set Filter
open scoped ComplexConjugate
namespace UV.SectorPlane.OrderedOpenSlab
variable (G : OrderedOpenSlab)
abbrev times := (volume : Measure ℝ).restrict (Icc (-G.T) G.T)
abbrev cell := twoBandTorusCell G.L₁ G.L₂ G.L₃
abbrev positions := (volume : Measure Spatial).restrict G.cell
instance : IsFiniteMeasure G.positions := isFiniteMeasure_restrict.mpr <| ne_top_of_le_ne_top
  (isCompact_closedBall (0:Spatial) (G.L₁+G.L₂+G.L₃)).measure_lt_top.ne <|
  measure_mono fun x hx => by simpa using twoBand_torus_cell_norm hx
abbrev slab := twoBandSlabMeasure G.T G.L₁ G.L₂ G.L₃
abbrev space := Lp ℂ 2 G.slab

theorem slab_product : G.slab = G.times.prod G.positions := by rw [times,positions,Measure.prod_restrict]; rfl

private def lpEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (h : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  __ := Lp.compMeasurePreservingₗᵢ ℂ e h
  invFun := Lp.compMeasurePreserving e.symm h.symm
  left_inv f := by
    apply Lp.ext
    obtain hh := h.symm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f h)
    exact (Lp.coeFn_compMeasurePreserving _ h.symm).trans (hh.trans (by simp [Function.comp_def]))
  right_inv f := by
    apply Lp.ext
    obtain hh := h.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f h.symm)
    exact (Lp.coeFn_compMeasurePreserving _ h).trans (hh.trans (by simp [Function.comp_def]))

def timeCoordinates : G.space ≃ₗᵢ[ℂ] SlabFiber.ProductL2 G.positions G.times :=
  lpEquiv MeasurableEquiv.prodComm (by rw [G.slab_product]; exact measurePreserving_swap)

def spaceCoordinates : G.space ≃ₗᵢ[ℂ] SlabFiber.ProductL2 G.times G.positions :=
  lpEquiv (MeasurableEquiv.refl _) (by rw [G.slab_product]; exact MeasurePreserving.id _)

def onsiteFamily (upper : Bool) : SlabFiber.Family (Z := Spatial) G.times where
  kernel := orderedOnsiteFiber upper G.temporal G.mass.le G.q
  measurable := (twoBand_slab_temporal_factor_measurable upper G.temporal G.m G.q).comp
    (show Measurable (fun p : (Spatial × ℝ) × ℝ => ((p.1.2,p.1.1),(p.2,p.1.1))) by fun_prop)
  normBound := 1/G.m
  nonneg := one_div_nonneg.mpr G.mass.le
  opBound := ordered_onsite_fiber_contraction upper G.temporal G.mass G.q G.T

/-- The actual causal onsite inverse; its spatial position is held fixed. -/
def onsite (upper : Bool) : G.space →L[ℂ] G.space :=
  G.timeCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ((SlabFiber.operator _ _ (G.onsiteFamily upper)).comp G.timeCoordinates.toContinuousLinearEquiv.toContinuousLinearMap)

theorem onsite_bound (upper : Bool) : ‖G.onsite upper‖ ≤ 1/G.m := by
  apply (G.onsite upper).opNorm_le_bound (one_div_nonneg.mpr G.mass.le)
  intro f
  change ‖G.timeCoordinates.symm ((SlabFiber.operator _ _ (G.onsiteFamily upper)) (G.timeCoordinates f))‖ ≤ _
  rw [G.timeCoordinates.symm.norm_map,← G.timeCoordinates.norm_map f]
  exact ((SlabFiber.operator _ _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (SlabFiber.operator_bound _ _ _) (norm_nonneg _))

private theorem onsite_reverse (x : Spatial) (t : ℝ) : ∀ᵐ s ∂G.times,
    conj ((G.onsiteFamily true).kernel x |>.val s t) = ((-1:ℝ):ℂ)*((G.onsiteFamily false).kernel x).val t s := by
  have hne : ∀ᵐ s ∂G.times, s ≠ t := ae_iff.mpr (by simp)
  filter_upwards [hne] with s hs
  have hphase : conj (twoBandOnsiteTransport G.φ G.q s t x) = twoBandOnsiteTransport G.φ G.q t s x := by
    unfold twoBandOnsiteTransport
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul,map_sub,map_neg,Complex.conj_I,Complex.conj_ofReal,neg_neg,Complex.ofReal_sub]
    ring
  change conj (twoBandSlabTemporalFactor true G.φ G.m G.q (s,x) (t,x)) = _ * twoBandSlabTemporalFactor false G.φ G.m G.q (t,x) (s,x)
  rw [twoBandSlabTemporalFactor,twoBandSlabTemporalFactor,map_mul,Complex.conj_ofReal,hphase,abs_sub_comm s t]
  change ((if t ≤ s then (1:ℝ) else 0) * exp (-G.m*|t-s|) : ℝ) * _ =
    ((-1:ℝ):ℂ)*(((if t < s then (-1:ℝ) else 0)* exp (-G.m*|t-s|):ℝ) * _)
  rcases lt_or_gt_of_ne hs with h | h
  · simp [not_le.mpr h,not_lt.mpr h.le]
  · simp [h,h.le]

theorem onsite_adjoint : (G.onsite true).adjoint = -G.onsite false := by
  have h := SlabFiber.adjoint_eq_of_kernel G.positions G.times (G.onsiteFamily true)
    (G.onsiteFamily false) (-1) (G.onsite_reverse)
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul] at h
  unfold onsite
  have hf : G.timeCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.adjoint = G.timeCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap := G.timeCoordinates.adjoint_eq_symm
  have hb : G.timeCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint = G.timeCoordinates.toContinuousLinearEquiv.toContinuousLinearMap := G.timeCoordinates.symm.adjoint_eq_symm
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,hf,hb,h]
  ext f; simp

/-- The instantaneous Wilson kernel on a single spatial cell. -/
def spatialValue (t : ℝ) (x y : Spatial) : ℂ := by
  classical
  exact if x ∈ G.cell ∧ y ∈ G.cell then twoBandPeriodizedHop G.A G.q G.g G.σ G.L₁ G.L₂ G.L₃ t x y else 0

set_option maxHeartbeats 800000 in
private theorem spatial_value_measurable : Measurable (fun p : (ℝ × Spatial) × Spatial =>
    G.spatialValue p.1.1 p.1.2 p.2) := by
  let forward : (ℝ × Spatial) × Spatial → ℝ × Spatial × Spatial := fun p => (p.1.1,p.1.2,p.2)
  have hm : Measurable forward := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hF := (twoBand_periodized_hop_measurable G.spatial G.q G.g G.width G.periods.1 G.periods.2.1 G.periods.2.2).comp hm
  have hc := twoBand_torus_cell_measurable G.L₁ G.L₂ G.L₃
  exact Measurable.ite ((hc.preimage (measurable_snd.comp measurable_fst)).inter
    (hc.preimage measurable_snd)) hF measurable_const

private def spatialKernel (t : ℝ) : SlabKernel.Bounded Spatial where
  val := G.spatialValue t
  measurable := G.spatial_value_measurable.comp (show Measurable (fun p : Spatial × Spatial => ((t,p.1),p.2)) by fun_prop)
  bound := (twoBand_periodized_hop_bounded G.A G.q G.g G.width G.periods.1 G.periods.2.1 G.periods.2.2).choose
  nonneg := (twoBand_periodized_hop_bounded G.A G.q G.g G.width G.periods.1 G.periods.2.1 G.periods.2.2).choose_spec.1
  bounded x y := by
    unfold spatialValue; split_ifs with h
    · exact ((twoBand_periodized_hop_bounded G.A G.q G.g G.width G.periods.1 G.periods.2.1 G.periods.2.2).choose_spec.2 t x y h.1 h.2).2
    · simpa using (twoBand_periodized_hop_bounded G.A G.q G.g G.width G.periods.1 G.periods.2.1 G.periods.2.2).choose_spec.1

private theorem spatial_majorant (t : ℝ) (x y : Spatial) :
    ‖(G.spatialKernel t).val x y‖ ≤ |G.g| * twoBandHeatEnvelope G.σ G.L₁ G.L₂ G.L₃ x y := by
  change ‖G.spatialValue t x y‖ ≤ _
  unfold spatialValue
  split_ifs
  · exact twoBand_periodized_hop_envelope G.A G.q G.g G.width G.periods.1 G.periods.2.1 G.periods.2.2 t x y
  · simpa using mul_nonneg (abs_nonneg G.g) (twoBand_heat_envelope_nonneg _ _ _ _ _ _)

set_option maxHeartbeats 800000 in
private theorem spatial_kernel_norm (t : ℝ) : ‖SlabKernel.operator G.positions (G.spatialKernel t)‖ ≤ |G.g| := by
  let K := G.spatialKernel t
  let E := twoBandHeatEnvelope G.σ G.L₁ G.L₂ G.L₃
  have hb (x : Spatial) (f : Spatial → ℝ) (hf : Measurable f) (hn : ∀ y, 0 ≤ f y) (h : ∀ y, f y ≤ |G.g| * E x y) :
      (∫ y, f y ∂G.positions) ≤ |G.g| := by
    have he := twoBand_heat_envelope_mass G.width G.periods.1 G.periods.2.1 G.periods.2.2 x
    have hi : Integrable (E x) G.positions := Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
    have hI := (hi.const_mul |G.g|).mono' hf.aestronglyMeasurable (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hn y)]; exact h y)
    exact (integral_mono hI (hi.const_mul _) h).trans_eq (by rw [integral_const_mul,show (∫ y, E x y ∂G.positions)=1 from he,mul_one])
  apply SlabKernel.schur_test _ _ (abs_nonneg _)
  · intro x; exact hb x _ (K.measurable.comp (measurable_const.prodMk measurable_id)).norm
      (fun _ => norm_nonneg _) (G.spatial_majorant t x)
  · intro y
    apply hb y _ (K.measurable.comp (measurable_id.prodMk measurable_const)).norm (fun _ => norm_nonneg _)
    intro x; change ‖K.val x y‖ ≤ |G.g| * twoBandHeatEnvelope G.σ G.L₁ G.L₂ G.L₃ y x
    exact (G.spatial_majorant t x y).trans_eq (congrArg (|G.g| *·) (twoBand_heat_envelope_symm _ _ _ _ y x))

def spatialFamily : SlabFiber.Family (Z := ℝ) G.positions where
  kernel := G.spatialKernel
  measurable := G.spatial_value_measurable
  normBound := |G.g|
  nonneg := abs_nonneg _
  opBound := G.spatial_kernel_norm

def hop : G.space →L[ℂ] G.space :=
  G.spaceCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ((SlabFiber.operator _ _ G.spatialFamily).comp G.spaceCoordinates.toContinuousLinearEquiv.toContinuousLinearMap)

theorem hop_bound : ‖G.hop‖ ≤ |G.g| := by
  apply G.hop.opNorm_le_bound (abs_nonneg _)
  intro f
  change ‖G.spaceCoordinates.symm ((SlabFiber.operator _ _ G.spatialFamily) (G.spaceCoordinates f))‖ ≤ _
  rw [G.spaceCoordinates.symm.norm_map,← G.spaceCoordinates.norm_map f]
  exact ((SlabFiber.operator _ _ _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (SlabFiber.operator_bound _ _ _) (norm_nonneg _))

theorem hop_adjoint (hp : ∀ t (n : ℤ × ℤ × ℤ) (x : Spatial),
    G.A (t,x+repairTorusMomentum G.L₁ G.L₂ G.L₃ n) = G.A (t,x)) : G.hop.adjoint = G.hop := by
  have h := SlabFiber.adjoint_eq_of_kernel G.times G.positions G.spatialFamily G.spatialFamily 1 (by
    intro t x
    filter_upwards with y
    change conj (G.spatialValue t y x) = ((1:ℝ):ℂ)*G.spatialValue t x y
    unfold spatialValue
    by_cases hx : x ∈ G.cell <;> by_cases hy : y ∈ G.cell <;> simp [hx,hy,twoBand_periodized_hop_hermitian G.A G.q G.g G.σ G.L₁ G.L₂ G.L₃ t (hp t) x y])
  simp only [Complex.ofReal_one,one_smul] at h
  unfold hop
  have hf : G.spaceCoordinates.toContinuousLinearEquiv.toContinuousLinearMap.adjoint = G.spaceCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap := G.spaceCoordinates.adjoint_eq_symm
  have hb : G.spaceCoordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint = G.spaceCoordinates.toContinuousLinearEquiv.toContinuousLinearMap := G.spaceCoordinates.symm.adjoint_eq_symm
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,hf,hb,h]
  ext f; simp

end UV.SectorPlane.OrderedOpenSlab
