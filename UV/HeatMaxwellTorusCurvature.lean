import UV.EuclideanLatticeGaussianLimit
import UV.ContinueHeatMaxwellNativeCoefficient
import UV.ExtendNativeHolonomyDeterminant
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Reciprocal-lattice estimates in the soft Maxwell test on a fixed
sector plane. The charged quadratic integrand includes the direct contact
and the bubble for the prescribed orthogonal unit directions. -/
noncomputable section
namespace UV.HeatMaxwell
open Real MeasureTheory Filter Set UV.SectorPlane UV.EuclideanLattice UV.RelativeSoft
open scoped Topology RealInnerProductSpace

local instance softLatticeMeasurable : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance softLatticeBorel : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

private theorem quadratic_continuous {m a : ℝ} (hm : 0<m) (ha : 0<a) : Continuous (heatSectorQuadratic m a) := by
  have q : Continuous (fun k : EuclideanPlaneMomentum => heatNormalizedGaussian ((m*a)^2) (‖k‖^2)) := by
    unfold heatNormalizedGaussian heatRadius
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro k
      positivity
  unfold heatSectorQuadratic
  simp only [heatTwoMarkQuadratic_expand,heatAngle00,heatAngle01,heatAngle10,heatAngle11]
  fun_prop (disch := positivity)

private theorem quadratic_gaussian {m a : ℝ} (hm : 0<m) (ha : 0<a) :
    ∃ C : ℝ, 0≤C ∧ ∀ k, |heatSectorQuadratic m a k| ≤ C*exp (-(‖k‖^2/4)) := by
  let X := heatNativeCurve (mul_pos hm ha)
  obtain ⟨C,hC,bd⟩ := X.gaussian_bound
  refine ⟨C/2,by positivity,fun k => ?_⟩
  have h0 : (fun t => X.value t k) = heatNativeResponse (m*a) k := funext fun t => heat_native_curve_value _ t k
  have h1 : (fun t => X.first t k) = deriv (heatNativeResponse (m*a) k) := funext fun t => by
    rw [←h0,(X.deriv_value t k).deriv]
  have eq := (X.deriv_first 0 k).deriv
  rw [h1,heat_native_pointwise_second (mul_pos hm ha)] at eq
  have e : 2*heatSectorQuadratic m a k = X.second 0 k := eq
  have cap := (bd 0 k (by norm_num)).2.2
  rw [←e,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at cap
  change _ ≤ _*exp (-‖k‖^2/4) at cap
  rw [neg_div] at cap
  linarith

private theorem winding_gaussian {d : ℝ} (hd : 0<d) :
    Summable (fun z : Index 4 => heatLoopMajorant (heatSectorCoordinates.symm (gridPoint d z))) := by
  let A (_i : Fin 4) (k : ℤ) := exp (-((d^2/4)*(k:ℝ)^2))
  have row (i : Fin 4) : Summable (A i) := UV.ExtendNativeHolonomy.normalWinding_gaussian_summable
    (show 0<d^2/4 by positivity)
  apply (UV.wilson_summable_product (g:=A) (fun _ _ => (exp_pos _).le) row).congr
  intro z
  simp only [heatLoopMajorant,heatSectorCoordinates.symm.norm_map,EuclideanSpace.norm_sq_eq,A,←Real.exp_sum]
  congr 1
  rw [neg_div,Finset.sum_div,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -((d^2/4)*(z i:ℝ)^2) = -(‖d*(z i:ℝ)‖^2/4)
  rw [Real.norm_eq_abs,sq_abs]
  ring

/-- At every fixed positive spacing both external derivatives of the whole
native lattice bubble plus contact can be taken under the charged sum. -/
theorem native_torus_second {d m a : ℝ} (hd : 0<d) (hm : 0<m) (ha : 0<a) :
    let K := fun z : Index 4 => heatSectorCoordinates.symm (gridPoint d z)
    let Y := fun t : ℝ => ∑' z, heatNativeResponse (m*a) (K z) t
    deriv (deriv Y) 0 / 2 = ∑' z, heatSectorQuadratic m a (K z) := by
  intro K Y
  let X := heatNativeCurve (mul_pos hm ha)
  obtain ⟨C,_,cap⟩ := X.gaussian_bound
  let U := fun z : Index 4 => C*heatLoopMajorant (K z)
  have hu : Summable U := (winding_gaussian hd).mul_left _
  let I := Ioo (-1:ℝ) 1
  have tip : 0∈I := by constructor <;> norm_num
  have small (t : ℝ) (ht : t∈I) : |t|≤1 := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
  have d1 (t : ℝ) (ht : t∈I) : HasDerivAt Y (∑' z, X.first t (K z)) t := by
    have h := hasDerivAt_tsum_of_isPreconnected (g:=fun z t => X.value t (K z))
      (g':=fun z t => X.first t (K z)) hu isOpen_Ioo isPreconnected_Ioo
      (fun z t _ => X.deriv_value t (K z)) (fun z t ht => (cap t (K z) (small t ht)).2.1)
      tip (hu.of_norm_bounded fun z => (cap 0 (K z) (by norm_num)).1) ht
    simpa only [Y,X,heat_native_curve_value] using h
  have d2 := hasDerivAt_tsum_of_isPreconnected (g:=fun z t => X.first t (K z))
    (g':=fun z t => X.second t (K z)) hu isOpen_Ioo isPreconnected_Ioo
    (fun z t _ => X.deriv_first t (K z)) (fun z t ht => (cap t (K z) (small t ht)).2.2)
    tip (hu.of_norm_bounded fun z => (cap 0 (K z) (by norm_num)).2.1) tip
  have localEq : deriv Y =ᶠ[𝓝 0] (fun t => ∑' z, X.first t (K z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds tip] with t ht
    exact (d1 t ht).deriv
  rw [localEq.deriv_eq,d2.deriv,←tsum_div_const]
  apply tsum_congr
  intro z
  have val : (fun t => X.value t (K z)) = heatNativeResponse (m*a) (K z) := funext fun t => heat_native_curve_value _ t _
  have first : (fun t => X.first t (K z)) = deriv (heatNativeResponse (m*a) (K z)) := funext fun t => by
    rw [←val,(X.deriv_value t (K z)).deriv]
  have scalar := (X.deriv_first 0 (K z)).deriv
  rw [first,heat_native_pointwise_second (mul_pos hm ha)] at scalar
  change X.second 0 (K z) / 2 = heatSectorQuadratic m a (K z)
  rw [←scalar]
  unfold heatSectorQuadratic
  ring

/-- Summing the native one-loop Taylor coefficient on the entire charged
lattice of a growing torus gives the strictly positive continuum Maxwell
coefficient for every positive mass and heat-link width.
Here d is the dimensionless reciprocal spacing (a/R for period 2πR). -/
theorem quadratic_torus_limit {m a : ℝ} (hm : 0<m) (ha : 0<a)
    (d : ℕ→ℝ) (hd : ∀ i,0<d i) (mesh : Tendsto d atTop (𝓝 0)) :
    let F := fun p : ScalarMomentum => heatSectorQuadratic m a (heatSectorCoordinates.symm p)
    let B := fun j => (4/(2*π)^4)*((d j)^4 * ∑' z : Index 4, F (gridPoint (d j) z))
    Tendsto B atTop (𝓝 (heatTransverseSoftCoefficient m a)) ∧ ∀ᶠ j in atTop, 0<B j := by
  intro F B
  have cont := (quadratic_continuous hm ha).comp heatSectorCoordinates.symm.continuous
  obtain ⟨C,hC,cap⟩ := quadratic_gaussian hm ha
  have bound (_i : ℕ) (p : ScalarMomentum) : |F p| ≤ C*exp (-((1/4:ℝ)*‖p‖^2)) := by
    simpa only [F,heatSectorCoordinates.symm.norm_map,one_div,div_eq_inv_mul,mul_one] using cap (heatSectorCoordinates.symm p)
  have meshLim := gaussian_grid_limit (u:=1/4) (by norm_num) hC d hd mesh (fun _ => F) F
    (fun _ => cont.measurable) bound (fun p => cont.continuousAt.tendsto.comp (cell_point_tendsto d hd mesh p))
  have integ : Integrable (heatSectorQuadratic m a) := by
    have H := (heat_native_second_integrable (mul_pos hm ha)).div_const 2
    exact H.congr (.of_forall fun k => by
      change deriv (deriv (heatNativeResponse (m*a) k)) 0 / 2 = _
      rw [heat_native_pointwise_second (mul_pos hm ha)]; unfold heatSectorQuadratic; ring)
  have changeVar := heatSectorCoordinates.symm.measurePreserving.integral_comp
    heatSectorCoordinates.symm.toHomeomorph.measurableEmbedding (heatSectorQuadratic m a)
  have total : (4/(2*π)^4)*(∫ p,F p) = heatTransverseSoftCoefficient m a :=
    (congrArg ((4/(2*π)^4)*·) changeVar).trans (heat_sector_polar_coefficient m a integ)
  have lim := meshLim.const_mul (4/(2*π)^4)
  rw [total] at lim
  exact ⟨lim, lim.eventually (Ioi_mem_nhds (heatTransverseSoftCoefficient_pos hm ha))⟩

/-- The actual finite-spacing response differentiated at zero soft transfer
has a strictly positive thermodynamic limit, with the full momentum sum,
the spin trace and the fixed orthogonal transverse unit test. -/
theorem native_torus_curvature_limit {m a : ℝ} (hm : 0<m) (ha : 0<a)
    (R : ℕ→ℝ) (hR : ∀ i,0<R i) (large : Tendsto R atTop atTop) :
    let d := fun i => a/R i
    let Y := fun i t => ∑' z : Index 4, heatNativeResponse (m*a) (heatSectorCoordinates.symm (gridPoint (d i) z)) t
    let B := fun i => (4/(2*π)^4)*((d i)^4*(deriv (deriv (Y i)) 0/2))
    Tendsto B atTop (𝓝 (heatTransverseSoftCoefficient m a)) ∧ ∀ᶠ i in atTop, 0<B i := by
  intro d Y B
  have hd (i) : 0<d i := div_pos ha (hR i)
  have mesh : Tendsto d atTop (𝓝 0) := by
    simpa only [d,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp large).const_mul a
  have row (i) : deriv (deriv (Y i)) 0/2 = ∑' z, heatSectorQuadratic m a (heatSectorCoordinates.symm (gridPoint (d i) z)) :=
    native_torus_second (hd i) hm ha
  unfold B
  simp only [row]
  exact quadratic_torus_limit hm ha d hd mesh

end UV.HeatMaxwell
