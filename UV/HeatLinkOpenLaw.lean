import UV.HeatLinkMassiveInverse
import UV.HeatLinkMaxwellVacuum

/-! Measurable open four-spinor coefficients. A dense sequence of L²
trial states and the uniform inverse bound determine a measurable solution
of the massive equation for jointly measurable backgrounds. -/

noncomputable section
open MeasureTheory Filter Set Real UV.SectorPlane
open scoped ComplexInnerProductSpace ENNReal Topology
attribute [local instance] Measure.Subtype.measureSpace
namespace UV.HeatLinkMarks

variable {Y : Type*} [MeasurableSpace Y]

private theorem resolvent_pair_measurable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {m : ℝ} (hm : 0<m)
    (T : Y → H →L[ℂ] H) (hs : ∀ z, (T z).adjoint= -T z) (v w : H)
    (hr : ∀ f : H, Measurable (fun z => ‖massShift m (T z) f-w‖)) :
    Measurable (fun z => inner ℂ v (massiveInverse hm (hs z) w)) := by
  classical
  obtain ⟨seq,hd⟩ := TopologicalSpace.exists_dense_seq H
  let δ := fun n : ℕ => 1/((n:ℝ)+1)
  let D := fun z => massShift m (T z)
  let R := fun z => massiveInverse hm (hs z)
  have hex (n : ℕ) (z : Y) : ∃ i : ℕ, ‖D z (seq i)-w‖<δ n := by
    let G := {a : H | ‖D z a-w‖<δ n}
    have hopen : IsOpen G := isOpen_lt (((D z).continuous.sub continuous_const).norm) continuous_const
    have hmem : R z w∈G := by
      change ‖massShift m (T z) (massiveInverse hm (hs z) w)-w‖<δ n
      rw [(inverse_identities hm (hs z) w).2,sub_self,norm_zero]; dsimp [δ]; positivity
    exact hd.exists_mem_open hopen ⟨_,hmem⟩
  let N := fun n z => Nat.find (hex n z)
  have hN (n) : Measurable (N n) := measurable_find (hex n) (fun i => measurableSet_lt (hr (seq i)) measurable_const)
  apply measurable_of_tendsto_metrizable (f := fun n z => inner ℂ v (seq (N n z)))
    (fun n => (measurable_of_countable (fun i : ℕ => inner ℂ v (seq i))).comp (hN n))
  apply tendsto_pi_nhds.mpr; intro z
  have hbound (n) : dist (seq (N n z)) (R z w)≤δ n/m := by
    rw [dist_eq_norm]
    have hD : D z (seq (N n z)-R z w)=D z (seq (N n z))-w := by rw [map_sub,(inverse_identities hm (hs z) w).2]
    have hlow := mass_lower hm (hs z) (seq (N n z)-R z w)
    change ‖seq (N n z)-R z w‖ ≤ ‖D z (seq (N n z)-R z w)‖/m at hlow
    rw [hD] at hlow
    exact hlow.trans (div_le_div_of_nonneg_right (Nat.find_spec (hex n z)).le hm.le)
  have ht : Tendsto (fun n => seq (N n z)) atTop (𝓝 (R z w)) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hbound (by simpa only [zero_div,δ] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const m))
  exact (continuous_const.inner (𝕜 := ℂ) continuous_id : Continuous (fun a : H => inner ℂ v a)).continuousAt.tendsto.comp ht

theorem spin_kernel_parameter (b : NormalReciprocalBasis) {σ e : Y → ℝ} (hσ : Measurable σ)
    (hp : ∀ z, 0<σ z) (he : Measurable e) {A : Y → OSFourSpace → OSFourSpace}
    (hA : Measurable (Function.uncurry A)) (cA : ∀ z, Continuous (A z)) :
    Measurable (fun p : (Y × SpinPoint) × SpinPoint => (fullKernel b (hp p.1.1) (e p.1.1) (cA p.1.1)).val p.1.2 p.2) := by
  let W := (Y × OSFourSpace) × OSFourSpace
  let f := fun p : W × (Fin 4 × Fin 4) => endpointSpin b (σ p.1.1.1) (e p.1.1.1) (A p.1.1.1) p.1.1.2 p.1.2 p.2
  have h : Measurable f := by
    apply measurable_from_prod_countable_left; intro ij
    exact endpoint_parameter (Y := W) (A := fun w => A w.1.1) b (hσ.comp measurable_fst.fst) (fun w => hp w.1.1)
      (he.comp measurable_fst.fst) (hA.comp (measurable_fst.fst.fst.prodMk measurable_snd))
      measurable_fst.snd measurable_snd ij.1 ij.2
  let g := fun p : (Y × SpinPoint) × SpinPoint => (((p.1.1,p.1.2.1),p.2.1),(p.1.2.2,p.2.2))
  have hg : Measurable g := ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.snd.prodMk measurable_snd.snd)
  exact Measurable.comp (f := g) (g := f) h hg

private theorem residual_measurable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : Y → SlabKernel.Bounded X) (hK : Measurable (fun p : (Y × X) × X => (K p.1.1).val p.1.2 p.2))
    (m : ℝ) (v w : Lp ℂ 2 μ) :
    Measurable (fun z => ‖massShift m (SlabKernel.operator μ (K z)) v-w‖) := by
  let g := (m:ℂ) • v-w
  let F := fun p : Y × X => (∫ t, (K p.1).val p.2 t*v t ∂μ) + g p.2
  have hF : Measurable F := ((hK.mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable).add
    ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have hEq (z) : ‖massShift m (SlabKernel.operator μ (K z)) v-w‖ = sqrt (∫ x, ‖F (z,x)‖^2 ∂μ) := by
    let t := SlabKernel.operator μ (K z) v
    have hD : massShift m (SlabKernel.operator μ (K z)) v-w=t+g := by change (m:ℂ) • v + t-w=t+((m:ℂ) • v-w); abel
    rw [hD,←Real.sqrt_sq (norm_nonneg (t+g)),WilsonKernel.l2_norm_square μ (t+g)]
    congr 1; apply integral_congr_ae
    filter_upwards [Lp.coeFn_add t g,SlabKernel.operator_coe μ (K z) v] with x hx ht
    simp only [hx,Pi.add_apply,t,ht,F]
  simp_rw [hEq]
  exact Real.continuous_sqrt.measurable.comp ((hF.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable)

theorem open_pair_parameter (b : NormalReciprocalBasis) {σ e : Y → ℝ} (hσ : Measurable σ)
    (hp : ∀ z, 0<σ z) (he : Measurable e) {m : ℝ} (hm : 0<m) {A : Y → OSFourSpace → OSFourSpace}
    (hA : Measurable (Function.uncurry A)) (cA : ∀ z, Continuous (A z)) (hper : ∀ z, LatticePeriodic b (A z))
    (v w : SpinSpace b) :
    Measurable (fun z => inner ℂ v (massiveInverse hm (full_skew (hp z) (e z) (cA z) (hper z)) w)) := by
  letI : Fact ((2:ℝ≥0∞)≠∞) := ⟨by norm_num⟩
  letI : SecondCountableTopology (SpinSpace b) := inferInstanceAs (SecondCountableTopology (Lp ℂ 2 (spinVolume b)))
  exact resolvent_pair_measurable hm _ _ v w fun f => residual_measurable _ _ (spin_kernel_parameter b hσ hp he hA cA) m f w

end UV.HeatLinkMarks
