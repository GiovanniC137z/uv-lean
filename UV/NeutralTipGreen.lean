import UV.NeutralTipGroundCharge

/-! Zero-energy radial Green kernel at j = 0, in the coordinate
u = r² ψ. The regular solution at the tip is r². The outer Dirichlet
solution is (1/r - r²)/3. -/
noncomputable section
namespace UV.OpticalPairVolume
open Set MeasureTheory Real
open private smooth_neutral_mode from UV.OpticalVolumeHeatLaw

private def outerSol (r : ℝ) := (r⁻¹-r^2)/3
private def outerSlope (r : ℝ) := (-(r⁻¹)^2-2*r)/3

def neutralGreen (r s : ℝ) := (min r s)^2 * outerSol (max r s)

theorem neutral_green_positive {r s : ℝ} (hr : r∈Ioo 0 1) (hs : s∈Ioo 0 1) :
    0<neutralGreen r s ∧ neutralGreen r s=neutralGreen s r := by
  have hx : 0<max r s := hr.1.trans_le (le_max_left ..)
  have hy : max r s<1 := max_lt hr.2 hs.2
  have hi : 1<(max r s)⁻¹ := (one_lt_inv₀ hx).mpr hy
  have lo : (max r s)^2<1 := by nlinarith only [sq_nonneg (max r s),mul_pos hx (sub_pos.mpr hy),hy]
  refine ⟨mul_pos (sq_pos_of_pos (lt_min hr.1 hs.1)) (div_pos (sub_pos.mpr (lo.trans hi)) (by norm_num)),?_⟩
  simp only [neutralGreen,min_comm r s,max_comm r s]

private theorem outer_diff {x : ℝ} (hx : 0<x) :
    HasDerivAt outerSol (outerSlope x) x ∧
    HasDerivAt outerSlope ((2/x^2)*outerSol x) x := by
  have hi := (hasDerivAt_id x).inv hx.ne'
  constructor
  · convert ((hi.sub (hasDerivAt_pow 2 x)).div_const 3) using 1
    dsimp [outerSlope]; field_simp
  · convert (((hi.pow 2).neg.sub ((hasDerivAt_id x).const_mul 2)).div_const 3) using 1
    dsimp [outerSol]; field_simp

/-- Green's identity on the neutral Friedrichs tip and outer Dirichlet
wall. The source can be any continuous forcing of the regular solution. -/
theorem neutral_green_solves {u v w f : ℝ→ℝ} (du : ∀ x, HasDerivAt u (v x) x)
    (dv : ∀ x, HasDerivAt v (w x) x) (cf : Continuous f) (wall : u 1=0)
    (ode : ∀ x∈Ioo (0:ℝ) 1, -w x+(2/x^2)*u x=f x) {r : ℝ} (hr : r∈Ioo 0 1) :
    (∫ s in (0:ℝ)..1,neutralGreen r s*f s)=u r := by
  let g := fun s => neutralGreen r s*f s
  have cu := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
  have cv := continuous_iff_continuousAt.mpr fun x => (dv x).continuousAt
  let L := fun s => outerSol r*(2*s*u s-s^2*v s)
  let R := fun s => r^2*(outerSlope s*u s-outerSol s*v s)
  have left (s : ℝ) (hs : s∈Icc 0 r) : g s=s^2*outerSol r*f s := by simp [g,neutralGreen,hs.2]
  have right (s : ℝ) (hs : s∈Icc r 1) : g s=r^2*outerSol s*f s := by simp [g,neutralGreen,hs.1]
  have oc : ContinuousOn outerSol (Icc r 1) := fun x hx =>
    (outer_diff (hr.1.trans_le hx.1)).1.continuousAt.continuousWithinAt
  have os : ContinuousOn outerSlope (Icc r 1) := fun x hx =>
    (outer_diff (hr.1.trans_le hx.1)).2.continuousAt.continuousWithinAt
  have cL : ContinuousOn L (Icc 0 r) := by dsimp [L]; fun_prop
  have cR : ContinuousOn R (Icc r 1) := by dsimp [R]; fun_prop
  have iL : IntervalIntegrable g volume 0 r := ContinuousOn.intervalIntegrable_of_Icc hr.1.le
    (ContinuousOn.congr (f:=fun s => s^2*outerSol r*f s) (by fun_prop) left)
  have iR : IntervalIntegrable g volume r 1 := ContinuousOn.intervalIntegrable_of_Icc hr.2.le
    (ContinuousOn.congr (f:=fun s => r^2*outerSol s*f s) (by fun_prop) right)
  have dl (s : ℝ) (hs : s∈Ioo 0 r) : HasDerivAt L (g s) s := by
    have eqn := ode s ⟨hs.1,hs.2.trans hr.2⟩
    rw [left s ⟨hs.1.le,hs.2.le⟩,←eqn]
    convert (((((hasDerivAt_id s).const_mul 2).mul (du s)).sub ((hasDerivAt_pow 2 s).mul (dv s))).const_mul (outerSol r)) using 1
    dsimp; field_simp [hs.1.ne']; ring
  have dr (s : ℝ) (hs : s∈Ioo r 1) : HasDerivAt R (g s) s := by
    have pos := hr.1.trans hs.1
    have eqn := ode s ⟨pos,hs.2⟩
    rw [right s ⟨hs.1.le,hs.2.le⟩,←eqn]
    convert ((((outer_diff pos).2.mul (du s)).sub ((outer_diff pos).1.mul (dv s))).const_mul (r^2)) using 1
    ring
  change (∫ s in (0:ℝ)..1,g s)=u r
  rw [←intervalIntegral.integral_add_adjacent_intervals iL iR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1.le cL dl iL,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2.le cR dr iR]
  simp only [L,R,outerSol,outerSlope,wall,inv_one,one_pow,sub_self,zero_div,zero_mul,mul_zero,zero_pow (by decide : 2≠0),sub_zero]
  field_simp [hr.1.ne']
  ring

/-- Ground-state transform of the neutral Green kernel at zero energy.
It averages over propagation times. -/
def neutralGreenTransition (r s : ℝ) :=
  neutralFrequency^2*neutralGreen r s*neutralEigenfunction neutralFrequency s /
    neutralEigenfunction neutralFrequency r

/-- The integral kernel acts on the manuscript's neutral eigenfunction.
Dividing by that *same* ground mode gives a positive resolvent transition
density of total mass one at every interior starting radius. -/
theorem neutral_ground_green_transition {r : ℝ} (hr : r∈Ioo 0 1) :
    let k := neutralFrequency
    let u := neutralEigenfunction k
    let p := fun s => k^2*neutralGreen r s*u s/u r
    (∀ s∈Ioo 0 1, 0<p s) ∧ (∫ s in (0:ℝ)..1,p s)=1 := by
  intro k u p
  obtain ⟨freq,_,wall,pos,ode⟩ := neutral_first_regular_mode
  have hk := pi_pos.trans freq.1
  have c := smooth_neutral_mode k
  have d := (contDiff_infty_iff_deriv.mp c).2
  have eqn := neutral_green_solves (fun x => (c.differentiable (by simp) x).hasDerivAt)
    (fun x => (d.differentiable (by simp) x).hasDerivAt) (continuous_const.mul c.continuous) wall ode hr
  refine ⟨fun s hs => div_pos (mul_pos (mul_pos (sq_pos_of_pos hk) (neutral_green_positive hr hs).1) (pos s hs)) (pos r hr),?_⟩
  dsimp only [p]
  have eq : (∫ s in (0:ℝ)..1,k^2*neutralGreen r s*u s)=u r := by
    convert eqn using 2
    funext s; ring
  rw [intervalIntegral.integral_div,eq,div_self (pos r hr).ne']

/-- The quartic ground density satisfies detailed balance and is
stationary for the normalized *resolvent* kernel. -/
theorem neutral_green_stationary {s : ℝ} (hs : s∈Ioo 0 1) :
    let ρ := fun r => r^4*UV.OpticalCurrentCone.neutralProfile r^2
    (∀ r∈Ioo 0 1, ρ r*neutralGreenTransition r s=ρ s*neutralGreenTransition s r) ∧
    (∫ r in Ioo (0:ℝ) 1,ρ r*neutralGreenTransition r s)=ρ s := by
  intro ρ
  let k := neutralFrequency
  let u := neutralEigenfunction k
  let N := sqrt (∫ y,y^4*UV.OpticalCurrentCone.regularProfile y^2 ∂UV.OpticalCurrentCone.interior)
  have density (r : ℝ) (hr : r∈Ioo 0 1) : ρ r=u r^2/N^2 := by
    change r^4*((u r/r^2)/N)^2=_
    rw [div_pow,div_pow]
    ring_nf
    field_simp [hr.1.ne']
  have bal (r : ℝ) (hr : r∈Ioo 0 1) : ρ r*neutralGreenTransition r s=ρ s*neutralGreenTransition s r := by
    rw [density r hr,density s hs]
    simp only [neutralGreenTransition,(neutral_green_positive hr hs).2]
    change u r^2/N^2*(k^2*neutralGreen s r*u s/u r)=u s^2/N^2*(k^2*neutralGreen s r*u r/u s)
    have ur : u r≠0 := (neutral_first_regular_mode.2.2.2.1 r hr).ne'
    have us : u s≠0 := (neutral_first_regular_mode.2.2.2.1 s hs).ne'
    by_cases hn : N=0
    · simp [hn]
    · field_simp [ur,us,hn]
  refine ⟨bal,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo bal,integral_const_mul,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le zero_le_one]
  exact (congrArg (ρ s * ·) (neutral_ground_green_transition hs).2).trans (mul_one _)

end UV.OpticalPairVolume
