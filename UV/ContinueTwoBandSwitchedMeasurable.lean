import UV.ContinueTwoBandSwitchedDepth

/-! Joint parameter measurability of the original periodic Wilson
kernels, including a varying spatial width and sampled backgrounds. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate

namespace UV.SectorPlane

variable {Y : Type*} [MeasurableSpace Y]

private theorem interval_parameter {f : Y × ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun u => ∫ s in (0:ℝ)..1, f (u,s)) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (hf.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) 1))).measurable

private theorem onsite_parameter {φ : Y → TwoBandPoint → ℝ} (hf : Measurable (Function.uncurry φ))
    {t s : Y → ℝ} {x : Y → Spatial} (ht : Measurable t) (hs : Measurable s) (hx : Measurable x)
    (q : ℝ) : Measurable (fun u => twoBandOnsiteTransport (φ u) q (t u) (s u) (x u)) := by
  have H (v : Y → ℝ) (hv : Measurable v) :
      Measurable (fun u => ∫ a in (0:ℝ)..v u, φ u (a,x u)) := by
    have e (u : Y) : v u * (∫ a in (0:ℝ)..1, φ u (v u*a,x u)) =
        ∫ a in (0:ℝ)..v u, φ u (a,x u) := by
      simpa only [smul_eq_mul,mul_zero,mul_one] using intervalIntegral.smul_integral_comp_mul_left
        (fun a => φ u (a,x u)) (a:=0) (b:=1) (v u)
    simp_rw [←e]
    exact hv.mul (interval_parameter (hf.comp (measurable_fst.prodMk
      (((hv.comp measurable_fst).mul measurable_snd).prodMk (hx.comp measurable_fst)))))
  change Measurable (fun u => Complex.exp (-Complex.I*(q:ℂ)*
    (((∫ a in (0:ℝ)..t u, φ u (a,x u))-(∫ a in (0:ℝ)..s u, φ u (a,x u)) : ℝ):ℂ)))
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp ((H t ht).sub (H s hs))))

private theorem spatial_wilson_parameter {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ}
    (hA : Measurable (Function.uncurry A)) {t : Y → ℝ} {x z : Y → Spatial}
    (ht : Measurable t) (hx : Measurable x) (hz : Measurable z) (q : ℝ) :
    Measurable (fun u => twoBandSpatialWilson (A u) q (t u) (x u) (z u)) := by
  have hL : Measurable (fun p : Y × ℝ => A p.1 (t p.1,x p.1+p.2 • z p.1)) :=
    hA.comp (measurable_fst.prodMk ((ht.comp measurable_fst).prodMk
      ((hx.comp measurable_fst).add (measurable_snd.smul (hz.comp measurable_fst)))))
  have hi := interval_parameter (f := fun p => A p.1 (t p.1,x p.1+p.2 • z p.1) (z p.1))
    ((show Continuous (fun p : (Spatial →L[ℝ] ℝ) × Spatial => p.1 p.2) from continuous_fst.clm_apply continuous_snd).measurable.comp (hL.prodMk (hz.comp measurable_fst)))
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hi))

private theorem periodized_parameter {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ}
    (hA : Measurable (Function.uncurry A)) {t σ : Y → ℝ} {x y : Y → Spatial}
    (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) (hσ : Measurable σ)
    (hpos : ∀ u, 0 < σ u) (q g : ℝ) {L₁ L₂ L₃ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    Measurable (fun u => twoBandPeriodizedHop (A u) q g (σ u) L₁ L₂ L₃ (t u) (x u) (y u)) := by
  let f := fun (k : ℤ × ℤ × ℤ) (u : Y) => twoBandWindingHop (A u) q g (σ u) L₁ L₂ L₃ (t u) (x u) (y u) k
  have hm (k : ℤ × ℤ × ℤ) : Measurable (f k) := by
    let z := fun u => y u-x u+repairTorusMomentum L₁ L₂ L₃ k
    have hz : Measurable z := (hy.sub hx).add_const _
    have hw := spatial_wilson_parameter hA ht hx hz q
    apply Measurable.mul _ hw
    change Measurable (fun u => ((g:ℂ)*(twoBandDisplacementDensity (σ u) (z u):ℂ)))
    unfold twoBandDisplacementDensity
    fun_prop
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (ℤ × ℤ × ℤ)))
    (fun s => Finset.measurable_sum s (fun k _ => hm k))
  apply tendsto_pi_nhds.mpr; intro u
  obtain ⟨F,hF,hb⟩ := twoBand_winding_gaussian_bound (A u) q g (hpos u) h₁ h₂ h₃ ‖y u-x u‖
  exact (hF.of_norm_bounded (hb (t u) (x u) (y u) le_rfl)).hasSum

theorem twoBand_slab_kernel_parameter (o : Bool)
    {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable (Function.uncurry A))
    {φ : Y → TwoBandPoint → ℝ} (hφ : Measurable (Function.uncurry φ))
    {σ : Y → ℝ} (hσ : Measurable σ) (hpos : ∀ u, 0 < σ u) {x y : Y → TwoBandPoint}
    (hx : Measurable x) (hy : Measurable y) (m q g : ℝ)
    {L₁ L₂ L₃ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    Measurable (fun u => twoBandSlabHopKernel o (A u) (φ u) m q g (σ u) L₁ L₂ L₃ (x u) (y u)) := by
  have hf := periodized_parameter hA hy.fst hx.snd hy.snd hσ hpos q g h₁ h₂ h₃
  have hb := periodized_parameter hA hy.fst hy.snd hx.snd hσ hpos q g h₁ h₂ h₃
  have hT := onsite_parameter hφ hx.fst hy.fst hx.snd q
  have ht : Measurable (fun u => Real.exp (-m*|(x u).1-(y u).1|)) := by fun_prop
  have H (a : Bool) : Measurable (fun u => if a then (if (y u).1 ≤ (x u).1 then (1:ℝ) else 0)
      else (if (x u).1 < (y u).1 then -1 else 0)) := by
    cases a <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact Measurable.ite (measurableSet_lt hx.fst hy.fst) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le hy.fst hx.fst) measurable_const measurable_const
  unfold twoBandSlabHopKernel
  apply Measurable.ite (((twoBand_torus_cell_measurable L₁ L₂ L₃).preimage hx.snd).inter
    ((twoBand_torus_cell_measurable L₁ L₂ L₃).preimage hy.snd)) _ measurable_const
  unfold twoBandDirectedSlabHop
  apply ((Complex.continuous_ofReal.measurable.comp ((H o).mul ht)).mul hT).mul
  cases o
  · exact Complex.continuous_conj.measurable.comp hb
  · exact hf

theorem switched_slab_cycle_parameter (T : ℝ) (o : ℕ)
    {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable (Function.uncurry A)) (cA : ∀ u, Continuous (A u))
    {φ : Y → TwoBandPoint → ℝ} (hφ : Measurable (Function.uncurry φ)) (cφ : ∀ u, Continuous (φ u))
    {σ : Y → ℝ} (hσ : Measurable σ) (hpos : ∀ u, 0 < σ u) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {L₁ L₂ L₃ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) :
    Measurable (fun u => switchedSlabCycle T (cA u) (cφ u) hm q g (hpos u) h₁ h₂ h₃ h hh hb o) := by
  let V := Fin (2*o+2) → TwoBandPoint
  let μ := Measure.pi (fun _ : Fin (2*o+2) => twoBandSlabMeasure T L₁ L₂ L₃)
  letI : IsFiniteMeasure μ := Measure.pi.instIsFiniteMeasure (fun _ : Fin (2*o+2) => twoBandSlabMeasure T L₁ L₂ L₃)
  let edge := fun (u : Y) (v : V) (i : Fin (2*o+2)) =>
    (h (v (i+1)).1:ℂ)*twoBandSlabHopKernel (!(decide (i.val%2=0))) (A u) (φ u) m q g (σ u)
      L₁ L₂ L₃ (v i) (v (i+1))
  have he (u : Y) : switchedSlabCycle T (cA u) (cφ u) hm q g (hpos u) h₁ h₂ h₃ h hh hb o =
      ∫ v, ∏ i, edge u v i ∂μ := by
    unfold switchedSlabCycle
    rw [SlabKernel.closed_cycle_vertex_integral]
    apply integral_congr_ae (ae_of_all _ fun v => ?_)
    apply Finset.prod_congr rfl; intro i _
    rw [finRotate_succ_apply]
    unfold SlabKernel.cycleSlot
    split_ifs with hi <;> simp [edge,hi,switchSlabInput,twoBandBoundedSlabHop]
  have hf (i : Fin (2*o+2)) : Measurable (fun p : Y × V => edge p.1 p.2 i) := by
    have hv (j : Fin (2*o+2)) : Measurable (fun p : Y × V => p.2 j) := (measurable_pi_apply j).comp measurable_snd
    apply (Complex.continuous_ofReal.measurable.comp (hh.comp (hv _).fst)).mul
    exact twoBand_slab_kernel_parameter (Y:=Y × V) (A:=fun p => A p.1) (φ:=fun p => φ p.1) _ (hA.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hσ.comp measurable_fst) (fun p => hpos p.1) (hv _) (hv _) m q g h₁ h₂ h₃
  simp_rw [he]
  exact (Finset.measurable_prod Finset.univ (fun i _ => hf i)).stronglyMeasurable.integral_prod_right'.measurable

theorem switched_slab_log_measurable (T : ℝ)
    {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable (Function.uncurry A)) (cA : ∀ u, Continuous (A u))
    {φ : Y → TwoBandPoint → ℝ} (hφ : Measurable (Function.uncurry φ)) (cφ : ∀ u, Continuous (φ u))
    {σ : Y → ℝ} (hσ : Measurable σ) (hpos : ∀ u, 0 < σ u) {m g : ℝ} (hg : |g| < m) (q : ℝ)
    {L₁ L₂ L₃ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃)
    (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) :
    Measurable (fun u => switchedSlabLog T (cA u) (cφ u) hg q (hpos u) h₁ h₂ h₃ h hh hb) := by
  classical
  let C := fun (n : ℕ) (u : Y) => switchedSlabCycle T (cA u) (cφ u) ((abs_nonneg g).trans hg.le) q g (hpos u)
    h₁ h₂ h₃ h hh hb n/(n+1)
  have hc (n : ℕ) : Measurable (C n) :=
    (switched_slab_cycle_parameter T n hA cA hφ cφ hσ hpos _ q g h₁ h₂ h₃ h hh hb).div_const _
  obtain ⟨w,b,_⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (twoBandSlabMeasure T L₁ L₂ L₃))
  apply Measurable.neg
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ)) (fun s => Finset.measurable_sum s (fun n _ => hc n))
  apply tendsto_pi_nhds.mpr; intro u
  exact (switched_slab_determinant T (cA u) (cφ u) hg q (hpos u) h₁ h₂ h₃ h hh hb b).1.of_norm.hasSum

/-- Under a probability law on depths and jointly measurable continuous
real backgrounds, the complete vacuum determinant has a strictly positive
finite average. Depth and backgrounds may be dependent. -/
theorem switched_slab_joint_vacuum (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : ℝ) (L : Fin 3 → ℝ) (hL : ∀ i, 0 < L i) {κ m g c : ℝ}
    (hκ : 0 < κ) (hg : |g| < m) (hc : 0 < c) (r : Y → ℝ) (hr : Measurable r)
    (htip : ∀ z, 0 < r z) (hmax : ∀ z, r z ≤ 1)
    (hmoment : Integrable (fun z => Real.exp (c/(r z)^3)) μ)
    {A : Y → TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Measurable (Function.uncurry A)) (cA : ∀ z, Continuous (A z))
    {φ : Y → TwoBandPoint → ℝ} (hφ : Measurable (Function.uncurry φ)) (cφ : ∀ z, Continuous (φ z))
    (hp : ∀ z t k x, A z (t,x+repairTorusMomentum (L 0) (L 1) (L 2) k) = A z (t,x))
    (q : ℝ) (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1) (n : ℕ) :
    let logZ := fun z => switchedSlabLog T (cA z) (cφ z) hg q
      (Real.sqrt_pos.mpr (mul_pos hκ (htip z))) (hL 0) (hL 1) (hL 2) h hh hb
    Integrable (fun z => (1+(r z)⁻¹)^n * (Complex.exp (logZ z)).re) μ ∧
      Integrable (fun z => Complex.exp (logZ z)) μ ∧ 0 < ∫ z, (Complex.exp (logZ z)).re ∂μ := by
  apply switched_slab_average μ T L hL hκ hg hc r hr htip hmax hmoment A cA φ cφ hp q h hh hb
  exact (switched_slab_log_measurable T hA cA hφ cφ (Real.continuous_sqrt.measurable.comp (measurable_const.mul hr))
    _ hg q _ _ _ h hh hb).aestronglyMeasurable

end UV.SectorPlane
