import UV.WickBoundaryProbe

/-! The three free reflected contractions vanish as complex pairings before
taking real parts in the Gaussian field. Both test functions are independent,
and the massive differential operator acts in the chosen sector chart. -/

noncomputable section
open scoped SchwartzMap FourierTransform ComplexConjugate

namespace UV.SectorPlane.Plane
variable {E : Type*} [NormedAddCommGroup E] (diamond : Plane E)

theorem osMassiveLocal_chart (m : ℝ) (u : OSProbe) :
    osMassiveLocal m (diamond.osChartProbe u) =
      diamond.osChartProbe (osMassiveLocal m u) := by
  apply (SchwartzMap.fourierTransformCLE ℂ).injective
  ext k
  change 𝓕 (osMassiveLocal m (diamond.osChartProbe u)) k =
      𝓕 (diamond.osChartProbe (osMassiveLocal m u)) k
  simp only [osMassiveLocal_fourier,osChartProbe_fourier,osMassiveSymbol,
    LinearIsometryEquiv.norm_map]

theorem osReflectedBlock_null_pair [InnerProductSpace ℝ E] {m : ℝ} (hm : 0 < m)
    (u h : OSPositiveTimeTest) :
    let f := osMassiveLocal m (diamond.osChartProbe u.probe)
    let g := diamond.osChartProbe h.probe
    tsupport f ⊆ {x | 0 < diamond.orientedGT (x 0)} ∧
    tsupport g ⊆ {x | 0 < diamond.orientedGT (x 0)} ∧
    osReflectedBlock m 0 f f = 0 ∧
    osReflectedBlock m 0 f g = 0 ∧
    osReflectedBlock m 0 g f = 0 := by
  refine ⟨(osMassiveLocal_tsupport m _).trans (diamond.osIndependentProbe_support u),
    diamond.osIndependentProbe_support h,?_⟩
  simp only [osMassiveLocal_chart,osReflectedBlock_chart]
  have hd := u.reflectedBlock_zero hm _ ((osMassiveLocal_tsupport m _).trans u.probe_support)
  have hc := u.reflectedBlock_zero hm _ h.probe_support
  refine ⟨hd,hc,?_⟩
  rw [← osReflectedBlock_hermitian,hc,map_zero]

end UV.SectorPlane.Plane
