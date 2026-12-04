import UV.HeatLinkSourceRadial
import UV.HeatLinkPhysicalCollar
import UV.ChargedHeatPreparation

/-! Transfer of the sharp determinant collar estimate to the absolute sum of
the original spin-chord graph. The Gibbs diagonal has two half-heat factors. -/
noncomputable section
open Classical MeasureTheory Real Set Finset UV.HeatLinkDeterminant UV.ChargedBridge
open UV.ContinueCollarHSIdentity (radialMeasure RadialL2 radial_l2_norm_sq_integral)
namespace UV.HeatLinkMarks.ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

def collarDensity (m κ r : ℝ) := bareWeight b m κ 0 r*(∑' z,‖D.bareAmplitude m (sqrt (κ*r)) r z‖)

theorem collar_majorant {m κ : ℝ} (hm : 0<m) (hκ : 0<κ) :
    ∃ (N : ℕ) (A : ℝ), 0≤A ∧ ∀ r∈Ioc (0:ℝ) 1,
      D.collarDensity m κ r ≤ A*bareWeight b m κ N r := by
  obtain ⟨C,hC,H⟩ := routed_graph_absolute b hm G
  let c := min (sqrt κ) 1
  have cp : 0<c := lt_min (sqrt_pos.mpr hκ) zero_lt_one
  let N := 4*G.cycles+2*G.photons
  let A := C*(sqrt κ)^G.extraMarks*((c^4)⁻¹)^G.cycles
  refine ⟨N,A,by dsimp only [A]; positivity,?_⟩
  intro r hr
  let σ := sqrt (κ*r)
  have hs : 0<σ := sqrt_pos.mpr (mul_pos hκ hr.1)
  have sEq : σ=sqrt κ*sqrt r := sqrt_mul hκ.le r
  have s1 : σ≤sqrt κ := by rw [sEq]; exact mul_le_of_le_one_right (sqrt_nonneg _) (sqrt_le_one.mpr hr.2)
  have cr : 0<c*r := mul_pos cp hr.1
  have lo : c*r≤min σ 1 := by
    refine le_min ?_ ((mul_le_of_le_one_left hr.1.le (min_le_right _ _)).trans hr.2)
    rw [sEq]
    exact mul_le_mul (min_le_left _ _) (by nlinarith [sq_sqrt hr.1.le,sqrt_nonneg r,sqrt_le_one.mpr hr.2])
      hr.1.le (sqrt_nonneg _)
  have H' := (H D.routing σ r hs hr.1).2
  rw [min_eq_left hr.2] at H'
  have zn := D.joint_sum hm hs hr.1
  have invbd := inv_anti₀ (pow_pos cr 4) (pow_le_pow_left₀ cr.le lo 4)
  have pol : (∑' z,‖D.bareAmplitude m σ r z‖) ≤ A*(r^N)⁻¹ := by
    apply (zn.2.trans H').trans
    calc
      _ ≤ C*(sqrt κ)^G.extraMarks*(((c*r)^4)⁻¹)^G.cycles*((r^2)⁻¹)^G.photons := by gcongr
      _ = _ := by simp only [A,N,mul_pow,mul_inv_rev,inv_pow,pow_add,pow_mul]; ring
  have he (N : ℕ) : bareWeight b m κ N r = (r^N)⁻¹*exp (freeLog b m σ) := by
    rw [bareWeight_eq b hm hκ hr.1,rpow_neg hr.1.le,rpow_natCast]
  have hz : bareWeight b m κ 0 r=exp (freeLog b m σ) := by simp [bareWeight_eq b hm hκ hr.1,σ]
  unfold collarDensity
  rw [hz,he]
  exact (mul_le_mul_of_nonneg_left pol (exp_pos _).le).trans_eq (by ring)

theorem measurable_collar {m κ : ℝ} (hm : 0<m) (hκ : 0<κ) :
    AEStronglyMeasurable (D.collarDensity m κ) radialMeasure := by
  let arg := fun r : ℝ => if 0<r then r else 1
  have mr : Measurable arg := Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  have pr (r) : 0<arg r := by dsimp only [arg]; split <;> positivity
  have meas := D.measurable_mass hm (continuous_sqrt.measurable.comp (mr.const_mul κ))
    (fun r => sqrt_pos.mpr (mul_pos hκ (pr r))) mr pr
  have hZ : Measurable (bareWeight b m κ 0) := by
    change Measurable (fun r => exp (-(0:ℝ)*log r+radialVacuumLog b m κ r))
    simpa only [neg_zero,zero_mul,zero_add,Function.comp_def] using
      (measurable_exp.comp (radialVacuumLog_measurable b m κ))
  apply (hZ.mul meas).aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp [collarDensity,arg,hr.1]

/-- The sum over the complete source momenta is inside the radial integral of
each prepared column; the sum over all prepared columns is absolutely finite. -/
theorem collar_graphs (J : AngularCharge) {m κ : ℝ} (hm : 0<m) (hκ : 0<κ) :
    ∃ (B : HilbertBasis (chargedBasis J).index ℂ RadialL2) (T : ℝ→RadialL2→L[ℂ]RadialL2),
      (∀ i,B i=radialComplexLift ((chargedBasis J).basis i)) ∧
      (∀ t, 0<t → ∀ f i,B.repr (T t f) i=(exp (-t*(chargedBasis J).energy i):ℂ)*B.repr f i) ∧
      ∀ t, 0<t →
      (∀ f, Integrable (fun r => D.collarDensity m κ r*‖T t f r‖^2) radialMeasure) ∧
      Summable (fun i => ∫ r,D.collarDensity m κ r*‖T t (B i) r‖^2 ∂radialMeasure) ∧
      ∀ S : RadialL2→L[ℂ]RadialL2, S≠0 → Summable (fun i => ‖S (B i)‖^2) →
      Summable (fun i => ∫ r,D.collarDensity m κ r*‖T t (S (B i)) r‖^2 ∂radialMeasure) := by
  obtain ⟨N,C,hC,H⟩ := D.collar_majorant hm hκ
  obtain ⟨B,T,A,hB,hT,rep,hs,_,_,prep⟩ := physical_charged_collar J b hm hκ (Nat.cast_nonneg N)
  refine ⟨B,T,hB,hT,?_⟩
  intro t ht
  have nonneg (r) : 0≤D.collarDensity m κ r :=
    mul_nonneg (exp_pos _).le (tsum_nonneg fun _ => norm_nonneg _)
  have column (f : RadialL2) : Integrable (fun r => D.collarDensity m κ r*‖T t f r‖^2) radialMeasure ∧
      (∫ r,D.collarDensity m κ r*‖T t f r‖^2 ∂radialMeasure) ≤ C*‖A t f‖^2 := by
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (A t f))).mp (Lp.memLp _)
    have bd : ∀ᵐ r ∂radialMeasure, D.collarDensity m κ r*‖T t f r‖^2 ≤ C*‖A t f r‖^2 := by
      filter_upwards [rep t ht f,ae_restrict_mem measurableSet_Ioc] with r h hr
      simp only [h,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (show 0≤bareWeight b m κ N r from (exp_pos _).le)]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (H r hr) (sq_nonneg ‖T t f r‖)
    have I := (hi.const_mul C).mono' ((D.measurable_collar hm hκ).mul ((Lp.aestronglyMeasurable (T t f)).norm.pow 2))
      (bd.mono fun r h => (Real.norm_of_nonneg (mul_nonneg (nonneg r) (sq_nonneg _))).le.trans h)
    refine ⟨I,(integral_mono_ae I (hi.const_mul C) bd).trans_eq ?_⟩
    rw [integral_const_mul,radial_l2_norm_sq_integral]
  have pos (f : RadialL2) : 0≤∫ r,D.collarDensity m κ r*‖T t f r‖^2 ∂radialMeasure :=
    integral_nonneg fun r => mul_nonneg (nonneg r) (sq_nonneg _)
  exact ⟨fun f => (column f).1,((hs t ht).mul_left C).of_nonneg_of_le (fun i => pos _) (fun i => (column _).2),
    fun S hn hS => (((prep t ht S hn hS).1).mul_left C).of_nonneg_of_le (fun i => pos _) (fun i => (column _).2)⟩

end UV.HeatLinkMarks.ChordGraph
