import UV.HeatLinkBackgroundFredholm

/-! Joint measurability for positive widths and sampled real straight
Wilson chords, including the full infinite-dimensional determinant. -/

noncomputable section
open MeasureTheory Real Filter Set UV.SectorPlane UV.HeatLinkDeterminant
open scoped RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatLinkMarks

variable {Y : Type*} [MeasurableSpace Y]

theorem endpoint_parameter (b : NormalReciprocalBasis) {σ e : Y → ℝ} (hσ : Measurable σ)
    (hpos : ∀ z, 0<σ z) (he : Measurable e) {A : Y → OSFourSpace → OSFourSpace}
    (hA : Measurable (Function.uncurry A)) {x y : Y → OSFourSpace}
    (hx : Measurable x) (hy : Measurable y) (i j : Fin 4) :
    Measurable (fun z => endpointSpin b (σ z) (e z) (A z) (x z) (y z) (i,j)) := by
  let v := fun (k : NormalReciprocalLattice b) (z : Y) => (k:OSFourSpace)+(y z-x z)
  have h (k : NormalReciprocalLattice b) : Measurable (fun z => liftedEntry (σ z) (e z) (A z) (x z) (v k z) i j) := by
    have hv : Measurable (v k) := measurable_const.add (hy.sub hx)
    have ha : Measurable (fun p : Y × ℝ => A p.1 (x p.1+p.2 • v k p.1)) :=
      hA.comp (measurable_fst.prodMk ((hx.comp measurable_fst).add (measurable_snd.smul (hv.comp measurable_fst))))
    have hI : Measurable (fun z => ∫ t in (0:ℝ)..1, ⟪v k z,A z (x z+t • v k z)⟫) := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      exact (((continuous_fst.inner (𝕜 := ℝ) continuous_snd).measurable.comp ((hv.comp measurable_fst).prodMk ha)).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable
    unfold liftedEntry chordPhase
    apply (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (he.mul hI)).mul_const _)).mul
    simp only [spinKernel,diracSlash,Matrix.smul_apply,Matrix.sum_apply]
    unfold density wilsonHeatWindow; fun_prop
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (NormalReciprocalLattice b)))
    (fun s => Finset.measurable_sum s (fun k _ => h k))
  exact tendsto_pi_nhds.mpr fun z => endpoint_entry_limit b (hpos z) (e z) (A z) (x z) (y z) i j

theorem chiral_kernel_parameter (u : Bool) (b : NormalReciprocalBasis) {σ e : Y → ℝ} (hσ : Measurable σ)
    (hpos : ∀ z, 0<σ z) (he : Measurable e) (m : ℝ) {A : Y → OSFourSpace → OSFourSpace}
    (hA : Measurable (Function.uncurry A)) (cA : ∀ z, Continuous (A z)) :
    Measurable (fun p : (Y × ChiralPoint) × ChiralPoint =>
      (chiralKernel u b (hpos p.1.1) (e p.1.1) m (cA p.1.1)).val p.1.2 p.2) := by
  let W := (Y × OSFourSpace) × OSFourSpace
  let f := fun p : W × (Fin 2 × Fin 2) => endpointSpin b (σ p.1.1.1) (e p.1.1.1) (A p.1.1.1) p.1.1.2 p.1.2
    (spinSlot u p.2.1,spinSlot (!u) p.2.2)
  have h : Measurable f := by
    apply measurable_from_prod_countable_left; intro ij
    exact endpoint_parameter (Y := W) (A := fun w => A w.1.1) b (hσ.comp measurable_fst.fst) (fun w => hpos w.1.1)
      (he.comp measurable_fst.fst) (hA.comp (measurable_fst.fst.fst.prodMk measurable_snd))
      measurable_fst.snd measurable_snd (spinSlot u ij.1) (spinSlot (!u) ij.2)
  let g := fun p : (Y × ChiralPoint) × ChiralPoint => (((p.1.1,p.1.2.1),p.2.1),(p.1.2.2,p.2.2))
  have hg : Measurable g := ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.snd.prodMk measurable_snd.snd)
  exact (measurable_const (a := (m:ℂ)⁻¹)).mul (Measurable.comp (f := g) (g := f) h hg)

private theorem gram_parameter {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : Y → SlabKernel.Bounded X) (hK : Measurable (fun p : (Y × X) × X => (K p.1.1).val p.1.2 p.2))
    (v w : Lp ℂ 2 μ) :
    Measurable (fun z => inner ℂ (SlabKernel.operator μ (K z) v) (SlabKernel.operator μ (K z) w)) := by
  let F := fun (a : Lp ℂ 2 μ) (p : Y × X) => ∫ t, (K p.1).val p.2 t*a t ∂μ
  have hF (a) : Measurable (F a) := (hK.mul ((Lp.stronglyMeasurable a).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hE (z) : inner ℂ (SlabKernel.operator μ (K z) v) (SlabKernel.operator μ (K z) w) =
      ∫ x, F w (z,x) * conj (F v (z,x)) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [SlabKernel.operator_coe μ (K z) v,SlabKernel.operator_coe μ (K z) w] with x hv hw
    rw [RCLike.inner_apply,hv,hw]
  simp_rw [hE]
  exact ((hF w).mul (Complex.continuous_conj.measurable.comp (hF v))).stronglyMeasurable.integral_prod_right'.measurable

theorem vacuum_parameter (b : NormalReciprocalBasis) {σ e : Y → ℝ} (hσ : Measurable σ)
    (hpos : ∀ z, 0<σ z) (he : Measurable e) (m : ℝ) {A : Y → OSFourSpace → OSFourSpace}
    (hA : Measurable (Function.uncurry A)) (cA : ∀ z, Continuous (A z))
    {I : Type} [Countable I] [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace b)) :
    Measurable (fun z => chiralVacuum (fun i => hopping false b (hpos z) (e z) m (cA z) (d i))) := by
  classical
  let U := fun z => hopping false b (hpos z) (e z) m (cA z)
  let K := fun z => chiralKernel false b (hpos z) (e z) m (cA z)
  have hK := chiral_kernel_parameter false b hσ hpos he m hA cA
  have hG (i j : I) : Measurable (fun z => inner ℂ (U z (d i)) (U z (d j))) :=
    gram_parameter _ K hK (d i) (d j)
  let F := fun (t : Finset I) (z : Y) => ((Matrix.gram ℂ (fun i : t => U z (d i))).det).re
  have hF (t : Finset I) : Measurable (F t) := by
    apply Complex.continuous_re.measurable.comp
    simp only [Matrix.det_apply,Matrix.gram,Matrix.of_apply]
    apply Finset.measurable_sum; intro s _
    simp only [Units.smul_def,zsmul_eq_mul]
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ => hG (s i) i)
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Finset I)))
    (fun s => Finset.measurable_sum s (fun t _ => hF t))
  apply tendsto_pi_nhds.mpr; intro z
  have hs := SlabKernel.operator_square_columns (chiralVolume b) (K z) d
  have hs' : Summable (fun i => ‖U z (d i)‖*‖U z (d i)‖) := by simpa only [←pow_two] using hs
  have h := schur_nuclear_minor_summable (fun i => U z (d i)) (fun i => U z (d i)) hs'
  exact (Complex.hasSum_re h.of_norm.hasSum).summable.hasSum

end UV.HeatLinkMarks
