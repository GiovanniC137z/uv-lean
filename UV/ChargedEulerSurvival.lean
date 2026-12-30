import UV.ChargedResolventBarrier
import UV.RadialHeatGram

/-! The scalar and operator Euler limits preserve both barriers in
the closed order cone. Continuity upgrades them to bounds everywhere. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival


def wallVector (k r : ℝ) := regularRadial (wall k r)
  (continuous_iff_continuousAt.mpr fun x => (wall_gradient k r x).continuousAt)

theorem unitVector_coe : ∀ᵐ x ∂radialMeasure, unitVector x = 1 :=
  regularRadial_coe _ _

theorem wall_coe (k r : ℝ) : ∀ᵐ x ∂radialMeasure, wallVector k r x = wall k r x :=
  regularRadial_coe _ _

theorem two_limits {J : AngularCharge} (b : ChargedBasis J) {t r : ℝ}
    (ht : 0<t) (hr : 0<r) :
    let k := rate J r
    let v := (data b).heat t unitVector
    nonnegativeRadial (unitVector-v) ∧
    nonnegativeRadial (exp (-(t*k^2)) • unitVector + wallVector k r - v) := by
  intro k v
  let U (n : ℕ) := (stepOp b (t/n))^[n] unitVector
  let a (n : ℕ) := resolventCoefficient (k^2) (t/n)^n
  have hv : Tendsto U atTop (𝓝 v) :=
    realRadialHeat_euler_limit (angularScale_pos J) b.basis (fun i => (b.energy i)⁻¹)
      b.eigen ht.le unitVector
  have ha : Tendsto a atTop (𝓝 (exp (-(t*k^2)))) := by
    simpa only [heatCoefficient_of_nonneg _ ht.le] using
      resolventCoefficient_euler_limit (sq_nonneg k) ht.le
  have h : ∀ᶠ n in atTop, nonnegativeRadial (unitVector-U n) ∧
      nonnegativeRadial (a n • unitVector + wallVector k r - U n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨f,hf,he,h1,h2⟩ := iteration b hr (div_pos ht (show (0:ℝ)<n by exact_mod_cast hn)) n
    have hf' : ∀ᵐ x ∂radialMeasure, U n x = f x := by unfold U; rw [he]; exact regularRadial_coe _ _
    constructor
    · filter_upwards [unitVector_coe,hf',Lp.coeFn_sub unitVector (U n),
        ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x hz hx hs h
      rw [hs,Pi.sub_apply,hz,hx]
      exact sub_nonneg.mpr (h1 x (Ioc_subset_Icc_self h))
    filter_upwards [unitVector_coe,hf',wall_coe k r,
      Lp.coeFn_sub (a n • unitVector+wallVector k r) (U n),
      Lp.coeFn_add (a n • unitVector) (wallVector k r),Lp.coeFn_smul (a n) unitVector,
      ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x hz hx hw hs hp hm h
    rw [hs,Pi.sub_apply,hp,Pi.add_apply,hm,Pi.smul_apply,smul_eq_mul,hz,hw,hx,mul_one]
    exact sub_nonneg.mpr (h2 x (Ioc_subset_Icc_self h))
  exact ⟨nonnegativeRadial_isClosed.mem_of_tendsto (tendsto_const_nhds.sub hv) (h.mono fun _ e => e.1),
    nonnegativeRadial_isClosed.mem_of_tendsto
      (((ha.smul tendsto_const_nhds).add tendsto_const_nhds).sub hv) (h.mono fun _ e => e.2)⟩

def survival {ι : Type*} (d : RadialHeatData ι) (t r : ℝ) :=
  ∫ x, d.heatKernel t r x ∂radialMeasure

theorem survival_eq {ι : Type*} (d : RadialHeatData ι) {t : ℝ} (ht : 0<t) (r : ℝ) :
    survival d t r = ⟪heatColumn d ht r,unitVector⟫ := by
  rw [realization]
  exact integral_congr_ae (unitVector_coe.mono fun _ hx => by dsimp only; rw [hx,mul_one])

theorem survival_continuous {ι : Type*} (d : RadialHeatData ι) {t : ℝ} (ht : 0<t) :
    Continuous (survival d t) :=
  ((heatColumn_continuous d ht).inner continuous_const).congr fun r => (survival_eq d ht r).symm

theorem survival_coe {ι : Type*} (d : RadialHeatData ι) {t : ℝ} (ht : 0<t) :
    ∀ᵐ x ∂radialMeasure, d.heat t unitVector x = survival d t x := by
  filter_upwards [d.heatKernel_realization ht unitVector] with x hx
  rw [hx,survival_eq d ht,realization]

theorem both {J : AngularCharge} (b : ChargedBasis J) {t r : ℝ}
    (ht : 0<t) (hr : r∈Ioc 0 1) :
    survival (data b) t r ≤ 1 ∧ survival (data b) t r ≤
      exp (-(t*((J:ℤ):ℝ)^2)/(256*r^8)) + exp (-|((J:ℤ):ℝ)|/(16*r^3)) := by
  let k := rate J r
  let v := (data b).heat t unitVector
  let a := exp (-(t*k^2))
  obtain ⟨h1,h2⟩ := two_limits b ht hr.1
  have hs := survival_continuous (data b) ht
  have le (g : ℝ → ℝ) (hg : Continuous g)
      (h : ∀ᵐ x ∂radialMeasure, survival (data b) t x ≤ g x) : survival (data b) t r ≤ g r :=
    min_eq_left_iff.mp (Measure.eqOn_Ioc_of_ae_eq volume (h.mono fun x hx => min_eq_left hx)
      (hs.inf hg).continuousOn hs.continuousOn hr)
  constructor
  · apply le (fun _ => 1) continuous_const
    filter_upwards [h1,Lp.coeFn_sub unitVector v,unitVector_coe,survival_coe (data b) ht]
      with x hx hs hz hv
    change 0 ≤ (unitVector-v) x at hx
    rw [hs,Pi.sub_apply,hz,show v x = _ from hv] at hx
    exact sub_nonneg.mp hx
  have hh : survival (data b) t r ≤ a + wall k r r := by
    apply le (fun x => a+wall k r x)
      (continuous_const.add (continuous_iff_continuousAt.mpr fun x => (wall_gradient k r x).continuousAt))
    filter_upwards [h2,Lp.coeFn_sub (a • unitVector + wallVector k r) v,
      Lp.coeFn_add (a • unitVector) (wallVector k r),Lp.coeFn_smul a unitVector,
      unitVector_coe,wall_coe k r,survival_coe (data b) ht] with x hx hb hp hm hz hw hv
    change 0 ≤ (a • unitVector + wallVector k r - v) x at hx
    rw [hb,Pi.sub_apply,hp,Pi.add_apply,hm,Pi.smul_apply,smul_eq_mul,hz,mul_one,hw,
      show v x = _ from hv] at hx
    exact sub_nonneg.mp hx
  apply hh.trans_eq
  unfold a wall k
  rw [rate_sq]
  have hp := hr.1
  congr 2
  · ring
  · unfold rate; field_simp; ring

end UV.ChargedSurvival
