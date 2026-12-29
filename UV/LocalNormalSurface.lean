import UV.LocalNormalFraction

/-! The boundary loss disappears for every fixed collection of offsets. The normalization is the actual volume in the spatial sector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {n:ℕ}
local notation "V" => Fin (n+1)
local notation "Rel" => (Fin n→S)
open scoped Pointwise
variable {D:Set S}

theorem fraction_le (b:Bornology.IsBounded D) (x:Rel):fraction D x≤1:=by
  have e:‖∫ c in D,testRoot D x c‖≤1*volume.real D:=by
    apply norm_setIntegral_le_of_norm_le_const b.measure_lt_top
    intro c _
    rw [Real.norm_of_nonneg (root_bound D x c).1]
    exact (root_bound D x c).2
  rw [Real.norm_eq_abs,one_mul] at e
  refine (mul_le_mul_of_nonneg_left (le_of_abs_le e) (inv_nonneg.mpr measureReal_nonneg)).trans ?_
  by_cases u:volume.real D=0
  · simp [u]
  rw [inv_mul_cancel₀ u]

theorem fraction_scale {R:ℝ} (h:0<R) (x:Rel):
    fraction (R • D) x=(volume.real D)⁻¹*(∫ c in D,testRoot (R • D) x (R • c)):=by
  rw [fraction,Measure.setIntegral_comp_smul_of_pos _ (testRoot (R • D) x) _ h,
    smul_eq_mul,measureReal_def,Measure.addHaar_smul_of_nonneg volume h.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),measureReal_def]
  rw [mul_inv,←mul_assoc,mul_comm _ ((volume D).toReal)⁻¹]

theorem fraction_limit (o:IsOpen D) (b:Bornology.IsBounded D) (u:D.Nonempty) (x:Rel):
    Tendsto (fun R:ℝ=>fraction (R • D) x) atTop (𝓝 1):=by
  letI:IsFiniteMeasure (volume.restrict D):=isFiniteMeasure_restrict.mpr b.measure_lt_top.ne
  have p:0<volume.real D:=ENNReal.toReal_pos (o.measure_pos volume u).ne' b.measure_lt_top.ne
  have e:Tendsto (fun R:ℝ=>∫ c in D,testRoot (R • D) x (R • c)) atTop (𝓝 (∫ _c in D,(1:ℝ))):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>1)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R h
      have y:Measurable (fun c:S=>(x,R • c)):=measurable_const.prodMk (by fun_prop)
      exact ((root_joint (o.smul₀ h.ne')).comp y).aestronglyMeasurable
    · filter_upwards with R
      filter_upwards with c
      rw [Real.norm_of_nonneg (root_bound ..).1]
      exact (root_bound ..).2
    · exact integrable_const _
    filter_upwards [ae_restrict_mem o.measurableSet] with c h
    exact tendsto_const_nhds.congr' ((root_eventual o x h).mono (fun _ j=>j.symm))
  rw [setIntegral_const,smul_eq_mul,mul_one] at e
  have y:=e.const_mul (volume.real D)⁻¹
  rw [inv_mul_cancel₀ p.ne'] at y
  exact y.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ h=>(fraction_scale h x).symm)


end UV.LocalNormal
