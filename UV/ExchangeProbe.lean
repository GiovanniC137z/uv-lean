import UV.ExchangeGeometry
import UV.SwitchedProbeFourier

/-! A single nonconstant unit-polarized torus sine mode detects the oriented
area of the contractible four-hop exchange. The harmonic readout uses the
actual depth of each edge. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory UV.SectorPlane
open scoped RealInnerProductSpace
attribute [local instance] Real.fact_zero_lt_one

def exchangeSineProbe (L T : ℝ) :=
  modeProbe (axisMode (2*π/L)) (ContinuousMap.const (Icc (0:ℝ) T) (-Complex.I))

private theorem axis_momentum (d : ℝ) :
    orderedTorusMomentum (fun _ => d) (axisMode d).winding=EuclideanSpace.single 0 d := by
  ext i
  by_cases h : i=0 <;> simp [orderedTorusMomentum,axisMode,EuclideanSpace.single_apply,Pi.single_apply,h]

theorem exchange_sine_chord {L : ℝ} (hL : 0<L) {T : ℝ} (t : Icc (0:ℝ) T)
    (x z : Spatial) {u : ℝ} (hu : 0≤u) :
    let d := 2*π/L
    probeChord L (exchangeSineProbe L T) t u x z =
      ∫ v in (0:ℝ)..1, z 1*(exp (-u*d)*sin (d*(x 0+v*z 0))) := by
  intro d
  have hd : 0<d := by dsimp [d]; positivity
  unfold probeChord exchangeSineProbe
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [harmonic_mode_probe (L:=L) _ _ _ hu,axis_momentum]
  change ⟪(_ : ℝ) • (EuclideanSpace.single (1:Fin 3) (1:ℝ)),z⟫=_
  simp [twoBandDisplacementWave,real_inner_smul_left,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    Complex.mul_re,Complex.exp_im,Real.norm_of_nonneg hd.le,d]
  ring_nf

private theorem sine_error (a h : ℝ) (hh : |h|≤1) :
    |sin (a+h)-sin a-h*cos a|≤h^2 := by
  let E := fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)
  have n (t : ℝ) : ‖(t:ℂ)*Complex.I‖=|t| := by simp [Real.norm_eq_abs]
  have err := Complex.norm_exp_sub_one_sub_id_le (x:=(h:ℂ)*Complex.I) ((n h).trans_le hh)
  let R := E a*(E h-1-(h:ℂ)*Complex.I)
  have rem : ‖R‖≤h^2 := by
    dsimp only [R,E]
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    simpa only [n,sq_abs] using err
  have id : R=E (a+h)-E a-E a*((h:ℂ)*Complex.I) := by
    dsimp [R,E]; rw [Complex.ofReal_add,add_mul,Complex.exp_add]; ring
  have im := (Complex.abs_im_le_norm R).trans rem
  rw [id] at im
  simpa [E,Complex.exp_im,Complex.exp_re,Complex.mul_im,mul_comm] using im

private theorem damped_sine_error {d s u a h : ℝ} (hd : 0<d)
    (hu : u∈Icc 0 (2*s^2)) (hh : |h|≤12*d*s) (sm : 12*d*s≤1) :
    |exp (-u*d)*sin (a+h)-(sin a+h*cos a)|≤(2*d+(12*d)^2)*s^2 := by
  have e₁ : exp (-u*d)≤1 := exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hu.1 hd.le])
  have e₂ : 1-exp (-u*d)≤u*d := by linarith [add_one_le_exp (-u*d)]
  have de : |(exp (-u*d)-1)*sin (a+h)|≤2*s^2*d := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr e₁),neg_sub]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr e₁) (abs_sin_le_one _)).trans
      (e₂.trans (mul_le_mul_of_nonneg_right hu.2 hd.le))
  have tr := sine_error a h (hh.trans sm)
  have sq := pow_le_pow_left₀ (abs_nonneg h) hh 2
  rw [sq_abs] at sq
  rw [show exp (-u*d)*sin (a+h)-(sin a+h*cos a) =
    (exp (-u*d)-1)*sin (a+h)+(sin (a+h)-sin a-h*cos a) by ring]
  exact (abs_add_le ..).trans (by nlinarith only [de,tr,sq])

private theorem start_bound {y : ExchangeShape} (hy : y∈exchangeWindow) (i : Fin 4) :
    |exchangeStarts y i 0|≤9 := by
  have bd (j : Fin 4) := (hy.2.2.2.2.1 j 0).le
  have a : |y 0 0|≤3 := bd 0
  have b : |y 1 0|≤3 := bd 1
  have c : |y 2 0|≤3 := bd 2
  fin_cases i
  · norm_num [exchangeStarts]
  · change |y 0 0|≤9; linarith
  · change |y 0 0+y 1 0|≤9; linarith [abs_add_le (y 0 0) (y 1 0)]
  · change |y 0 0+y 1 0+y 2 0|≤9
    linarith [abs_add_le (y 0 0) (y 1 0),abs_add_le (y 0 0+y 1 0) (y 2 0)]

private theorem affine_average (a b : ℝ) :
    (∫ v in (0:ℝ)..1,a+v*b)=a+b/2 := by
  have h : IntervalIntegrable (fun v : ℝ => v*b) volume 0 1 := (continuous_id.mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (f:=fun _ : ℝ => a) intervalIntegrable_const h,
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,integral_id]
  simp; ring

private theorem edge_error {L T : ℝ} (hL : 0<L) (t : Icc (0:ℝ) T) (x : Spatial)
    {y : ExchangeShape} (hy : y∈exchangeWindow) (i : Fin 4) {s u : ℝ} (hs : 0<s) (hu : u∈Icc 0 (2*s^2))
    (sm : 12*(2*π/L)*s≤1) :
    let d := 2*π/L
    let Y := exchangeEdges y i
    let P := exchangeStarts y i
    let a := d*x 0
    |probeChord L (exchangeSineProbe L T) t u (x+s • P) (s • Y) -
      (s*Y 1*sin a+d*s^2*cos a*(Y 1*(P 0+Y 0/2)))|≤3*(2*d+(12*d)^2)*s^3 := by
  intro d Y P a
  let h := fun v : ℝ => d*s*(P 0+v*Y 0)
  let U := fun v : ℝ => s*Y 1*(exp (-u*d)*sin (a+h v))
  let F := fun v : ℝ => s*Y 1*(sin a+h v*cos a)
  have hd : 0<d := by dsimp [d]; positivity
  have exactChord : probeChord L (exchangeSineProbe L T) t u (x+s • P) (s • Y) =
      ∫ v in (0:ℝ)..1,U v := by
    rw [exchange_sine_chord hL t _ _ hu.1]
    apply intervalIntegral.integral_congr; intro v _
    change s*Y 1*(exp (-u*d)*sin (d*((x 0+s*P 0)+v*(s*Y 0))))=_
    dsimp [U,h,a]; ring_nf
  have affine (v) : F v = (s*Y 1*(sin a+d*s*P 0*cos a)) + v*(s*Y 1*d*s*Y 0*cos a) := by dsimp [F,h]; ring
  have avg : (∫ v in (0:ℝ)..1,F v)=s*Y 1*sin a+d*s^2*cos a*(Y 1*(P 0+Y 0/2)) := by
    simp_rw [affine]; rw [affine_average]; ring
  rw [exactChord,←avg,←intervalIntegral.integral_sub (f:=U) (g:=F)
    (by apply Continuous.intervalIntegrable; dsimp [U,h]; fun_prop)
    (by apply Continuous.intervalIntegrable; dsimp [F,h]; fun_prop)]
  let C := 2*d+(12*d)^2
  have bound (v : ℝ) (hv : v∈uIoc (0:ℝ) 1) : ‖U v-F v‖≤3*C*s^3 := by
    have h01 : v∈Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using hv
    have y₀ : |Y 0|≤3 := (hy.2.2.2.2.1 i 0).le
    have y₁ : |Y 1|≤3 := (hy.2.2.2.2.1 i 1).le
    have hh : |h v|≤12*d*s := by
      rw [show h v=d*s*(P 0+v*Y 0) from rfl,abs_mul,abs_of_nonneg (mul_nonneg hd.le hs.le)]
      have val := abs_add_le (P 0) (v*Y 0)
      rw [abs_mul,abs_of_nonneg h01.1.le] at val
      have right := (mul_le_of_le_one_left (abs_nonneg _) h01.2).trans y₀
      nlinarith only [mul_le_mul_of_nonneg_left (show |P 0+v*Y 0|≤12 by linarith [start_bound hy i]) (mul_nonneg hd.le hs.le)]
    have eqn : U v-F v = s*Y 1*(exp (-u*d)*sin (a+h v)-(sin a+h v*cos a)) := by dsimp [U,F]; ring
    rw [eqn,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hs]
    have res := mul_le_mul (mul_le_mul_of_nonneg_left y₁ hs.le)
      (damped_sine_error (a:=a) hd hu hh sm) (abs_nonneg _) (by positivity : 0≤s*3)
    dsimp only [C]; nlinarith only [res]
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one,C] using intervalIntegral.norm_integral_le_of_norm_le_const bound

/-- The base point lies inside a single spatial coordinate chart and the
curl of the transverse sine mode is positive there. -/
def exchangeBaseWindow (L : ℝ) := {x : Spatial | ‖x‖<L/4 ∧ 1/2<cos ((2*π/L)*x 0)}

theorem exchange_base_positive {L : ℝ} (hL : 0<L) :
    IsOpen (exchangeBaseWindow L) ∧ 0<volume (exchangeBaseWindow L) := by
  have op : IsOpen (exchangeBaseWindow L) := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : Spatial => cos ((2*π/L)*x 0))))
  refine ⟨op,op.measure_pos volume ⟨0,?_⟩⟩
  change ‖(0:Spatial)‖<L/4 ∧ 1/2<cos ((2*π/L)*(0:Spatial) 0)
  constructor
  · simpa only [norm_zero] using div_pos hL (by norm_num : (0:ℝ)<4)
  · change (1/2:ℝ)<cos (_*0); norm_num

def exchangeProbeSum {T : ℝ} (L s : ℝ) (t : Fin 4 → Icc (0:ℝ) T)
    (u : Fin 4 → ℝ) (x : Spatial) (y : ExchangeShape) :=
  ∑ i,probeChord L (exchangeSineProbe L T) (t i) (u i) (x+s • exchangeStarts y i) (s • exchangeEdges y i)

/-- The constant part cancels on the closed polygon. The signed area is
the leading term of the actual Wilson probe, uniformly in the shape. -/
theorem exchange_probe_area {L T : ℝ} (hL : 0<L) {y : ExchangeShape} (hy : y∈exchangeWindow)
    (x : Spatial) (t : Fin 4 → Icc (0:ℝ) T) (u : Fin 4→ℝ) {s : ℝ} (hs : 0<s)
    (depth : ∀ i,u i∈Icc 0 (2*s^2)) (small : 12*(2*π/L)*s≤1) :
    let d := 2*π/L
    |exchangeProbeSum L s t u x y - d*s^2*cos (d*x 0)*exchangeArea y|≤12*(2*d+(12*d)^2)*s^3 := by
  intro d
  let a := d*x 0
  let Y := exchangeEdges y
  let P := exchangeStarts y
  let f := fun i => probeChord L (exchangeSineProbe L T) (t i) (u i) (x+s • P i) (s • Y i)
  let area := fun i => Y i 1*(P i 0+Y i 0/2)
  let g := fun i => s*Y i 1*sin a+d*s^2*cos a*area i
  have closed : (∑ i,Y i 1)=0 := by
    simp only [Fin.sum_univ_four,Y,exchangeEdges]
    change y 0 1+y 1 1+y 2 1+ -(y 0 1+y 1 1+y 2 1)=0
    ring
  have sum : (∑ i,g i)=d*s^2*cos a*exchangeArea y := by
    simp only [g,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,closed,mul_zero,zero_mul,zero_add]
    rfl
  change |(∑ i,f i)-d*s^2*cos a*exchangeArea y|≤_
  rw [←sum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => edge_error hL (t i) x hy i hs (depth i) small)
  apply total.trans_eq
  simp; dsimp [d]; ring

/-- On positive-volume sets of base points and shapes, a single unit
transverse Fourier polarization produces a lower bound proportional to r,
for every sufficiently small r and all four comparable readout depths. -/
theorem exchange_probe_floor {L : ℝ} (hL : 0<L) :
    ∃ r₀>0, ∀ r∈Ioc (0:ℝ) r₀, ∀ y∈exchangeWindow, ∀ x∈exchangeBaseWindow L,
    ∀ {T : ℝ} (t : Fin 4→Icc (0:ℝ) T) (u : Fin 4→ℝ), (∀ i,u i∈Icc 0 (2*r)) →
      ((2*π/L)/4)*r≤exchangeProbeSum L (sqrt r) t u x y := by
  let d := 2*π/L
  let C := 2*d+(12*d)^2
  have hd : 0<d := by dsimp [d]; positivity
  have hc : 0<C := by dsimp [C]; positivity
  let s₀ := min (1/(12*d)) (d/(48*C))
  have h₀ : 0<s₀ := by dsimp [s₀]; positivity
  refine ⟨s₀^2,sq_pos_of_pos h₀,?_⟩
  intro r hr y hy x hx T t u depth
  let s := sqrt r
  have sq : s^2=r := sq_sqrt hr.1.le
  have hs : 0<s := sqrt_pos.mpr hr.1
  have cap : s≤s₀ := sqrt_le_iff.mpr ⟨h₀.le,hr.2⟩
  have tiny := (le_div_iff₀ (show 0<12*d by positivity)).mp (cap.trans (min_le_left ..))
  have cost := (le_div_iff₀ (show 0<48*C by positivity)).mp (cap.trans (min_le_right ..))
  have err := exchange_probe_area hL hy x t u hs (fun i => by rw [sq]; exact depth i) (by linarith only [tiny])
  change |exchangeProbeSum L s t u x y-d*s^2*cos (d*x 0)*exchangeArea y|≤12*C*s^3 at err
  have cosA : 1/2≤cos (d*x 0) := hx.2.le
  have orient : 1≤exchangeArea y := hy.2.2.2.2.2.2.le
  have main := mul_le_mul_of_nonneg_left (mul_le_mul cosA orient zero_le_one (by linarith : 0≤cos (d*x 0)))
    (mul_nonneg hd.le (sq_nonneg s))
  change d/4*r≤_
  rw [←sq,sqrt_sq hs.le]
  nlinarith only [main,(abs_le.mp err).1,mul_le_mul_of_nonneg_right cost (sq_nonneg s)]

end UV.ClosedReturn
