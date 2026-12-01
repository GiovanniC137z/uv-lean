import UV.NeutralTipPairEndpoint
import UV.NeutralTipPairCreation

/-! The periodized physical hopping kernel is square-integrable on two
copies of the spatial cell at each positive depth. -/
noncomputable section
namespace UV.NeutralTipPair
open UV.SectorPlane Real Set MeasureTheory
open scoped ENNReal ComplexInnerProductSpace
open private UV.NeutralTipCharge.density UV.NeutralTipCharge.heatMass UV.NeutralTipCharge.heatMass_pos UV.NeutralTipCharge.denMoment from UV.NeutralTipChargeTail
open UV.NeutralTipCharge

/-- Uniform in the endpoint displacement on an arbitrary full-rank cell.
Compare each lattice sample with the integral of a wider Gaussian over its
cell, then unfold that integral. -/
theorem periodized_heat_bound (b : CellBasis) {t : ℝ} (ht : 0<t) :
    ∃ B : ℝ, ∀ s : Spatial, Summable (fun w : Periods b => heatDensity t ((w:Spatial)+s)) ∧
      (∑' w : Periods b,heatDensity t ((w:Spatial)+s))≤B := by
  obtain ⟨R,hR⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  let A := exp (R^2/(4*t)) / (boxVolume b*UV.NeutralTipCharge.heatMass t)
  have hV := box_volume_pos b
  have hM := UV.NeutralTipCharge.heatMass_pos ht
  have h2 : 0<2*t := by positivity
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A*UV.NeutralTipCharge.heatMass (2*t),fun s => ?_⟩
  let f := fun x : Spatial => UV.NeutralTipCharge.density (2*t) (x+s)
  have gI : Integrable (UV.NeutralTipCharge.density (2*t)) := by simpa using UV.NeutralTipCharge.denMoment h2 0
  have fi : Integrable f := gI.comp_add_right s
  let L := Periods b
  letI : MeasurableVAdd L Spatial := inferInstanceAs (MeasurableVAdd (Periods b).toAddSubgroup Spatial)
  letI : VAddInvariantMeasure L Spatial volume := inferInstanceAs (VAddInvariantMeasure (Periods b).toAddSubgroup Spatial volume)
  let a := fun w : L => ∫ x in cell b,f ((w:Spatial)+x)
  have total : (∑' w,a w)=UV.NeutralTipCharge.heatMass (2*t) :=
    ((ZSpan.isAddFundamentalDomain b volume).integral_eq_tsum'' f fi).symm.trans (integral_add_right_eq_self (μ:=volume) (UV.NeutralTipCharge.density (2*t)) s)
  have ha : Summable a := by
    by_contra hn
    exact (UV.NeutralTipCharge.heatMass_pos h2).ne' (total.symm.trans (tsum_eq_zero_of_not_summable hn))
  have bound (w : L) : heatDensity t ((w:Spatial)+s) ≤ A*a w := by
    let g := UV.NeutralTipCharge.density t ((w:Spatial)+s)
    have loc (x : Spatial) (hx : x∈cell b) : g≤exp (R^2/(4*t))*f ((w:Spatial)+x) := by
      have nx := hR x hx
      have h1 : ‖(w:Spatial)+x+s‖ ≤ ‖(w:Spatial)+s‖+‖x‖ := by
        simpa only [add_right_comm] using norm_add_le ((w:Spatial)+s) x
      have h2' := sq_le_sq' (by linarith [norm_nonneg ((w:Spatial)+x+s),norm_nonneg ((w:Spatial)+s),norm_nonneg x] : -(‖(w:Spatial)+s‖+‖x‖)≤‖(w:Spatial)+x+s‖) h1
      dsimp [g,f,UV.NeutralTipCharge.density]
      rw [←exp_add,exp_le_exp]
      field_simp
      nlinarith [sq_nonneg (‖(w:Spatial)+s‖-‖x‖),sq_le_sq' (by linarith [norm_nonneg x] : -R≤‖x‖) nx]
    have hi := setIntegral_mono_on (s:=cell b)
      (integrableOn_const (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne (C:=g))
      (((fi.comp_add_left (w:Spatial)).const_mul (exp (R^2/(4*t)))).integrableOn)
      (ZSpan.fundamentalDomain_measurableSet b) loc
    rw [setIntegral_const,smul_eq_mul,integral_const_mul] at hi
    change boxVolume b*g ≤ _*a w at hi
    change g / UV.NeutralTipCharge.heatMass t ≤ _ / _ * a w
    field_simp
    nlinarith
  have h := Summable.of_nonneg_of_le (fun w => div_nonneg (exp_pos _).le hM.le) bound (ha.mul_left A)
  exact ⟨h,(h.tsum_le_tsum bound (ha.mul_left A)).trans_eq (by rw [tsum_mul_left,total])⟩

def cellMeasure (b : CellBasis) : Measure Spatial := volume.restrict (cell b)
instance (b : CellBasis) : IsFiniteMeasure (cellMeasure b) := by
  constructor
  simpa [cellMeasure] using (ZSpan.fundamentalDomain_isBounded b).measure_lt_top

abbrev pairMeasure (b : CellBasis) := (cellMeasure b).prod (cellMeasure b)

/-- Square-integrability follows from the heat bound for every measurable
bounded phase or weighted phase. No winding cutoff is needed. -/
theorem lifted_pair_memLp (b : CellBasis) {t : ℝ} (ht : 0<t)
    (F : Spatial→Spatial→ℂ) (me : Measurable (Function.uncurry F)) (cap : ∀ x z, ‖F x z‖≤1) :
    MemLp (fun q : Spatial×Spatial => liftedPairKernel b t F q.1 q.2) 2 (pairMeasure b) := by
  obtain ⟨B,bound⟩ := periodized_heat_bound b ht
  let term := fun (w : Periods b) (q : Spatial×Spatial) =>
    (heatDensity t ((w:Spatial)+(q.2-q.1)):ℂ)*F q.1 ((w:Spatial)+(q.2-q.1))
  have est (q) (w) : ‖term w q‖≤heatDensity t ((w:Spatial)+(q.2-q.1)) := by
    change ‖(_ : ℂ)*_‖≤_
    have pos : 0≤heatDensity t ((w:Spatial)+(q.2-q.1)) := div_nonneg (exp_pos _).le (UV.NeutralTipCharge.heatMass_pos ht).le
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pos]
    exact mul_le_of_le_one_right pos (cap ..)
  have sum (q) := Summable.of_nonneg_of_le (fun w => norm_nonneg (term w q)) (est q) (bound (q.2-q.1)).1
  have m (w) : Measurable (term w) := by
    have z : Measurable (fun q : Spatial×Spatial => (w:Spatial)+(q.2-q.1)) := by fun_prop
    have d : Measurable (heatDensity t) := by unfold heatDensity UV.NeutralTipCharge.density; fun_prop
    exact (d.comp z).complex_ofReal.mul (me.comp (measurable_fst.prodMk z))
  apply MemLp.of_bound (C:=B)
  · apply Measurable.aestronglyMeasurable
    apply measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset (Periods b)))
      (f:=fun S q => ∑ w ∈ S,term w q)
    · intro S
      exact Finset.measurable_sum _ (fun w _ => m w)
    · exact tendsto_pi_nhds.mpr fun q => (sum q).of_norm.hasSum
  · exact ae_of_all _ fun q => (norm_tsum_le_tsum_norm (sum q)).trans
      (((sum q).tsum_le_tsum (est q) (bound _).1).trans (bound _).2)

end UV.NeutralTipPair
