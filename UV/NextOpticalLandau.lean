import UV.LateFinishLandau

/-! Closed transverse Landau integral by an explicit primitive, including
zero squared frequency for distinct neighboring levels. -/
noncomputable section
namespace UV.LateFinish
open Real MeasureTheory Set

theorem flat_covariance {m X : ℝ} (hm : 0<m) (hx : 0<X) :
    let H := 8*m^2*(1-2*m/√(4*m^2+X))/X
    1/(X*H) = 1/X + 1/(8*m^2) + 1/(4*m*(√(4*m^2+X)+2*m)) := by
  intro H
  let y := √(4*m^2+X)
  have hy : 0<y := by dsimp [y]; positivity
  have e : y^2=4*m^2+X := sq_sqrt (by positivity)
  have h : 0<y-2*m := by nlinarith
  change 1/(X*(8*m^2*(1-2*m/y)/X)) = 1/X + 1/(8*m^2) + 1/(4*m*(y+2*m))
  rw [show 1-2*m/y=(y-2*m)/y by rw [sub_div,div_self hy.ne']]
  rw [mul_div_cancel₀ _ hx.ne', ←mul_div_assoc, one_div, inv_div]
  generalize hz : y - 2*m = z
  have hp : 0<z := hz ▸ h
  field_simp
  subst z
  rw [show X = y^2 - 4*m^2 by linarith]
  ring

private def prim (X H : ℝ) (y d : ℝ) :=
  -2/(3*H)*(y/(√d)^3+8*X/H*(y/√d))

private theorem prim_deriv {X H : ℝ} (hh : 0<H) (y d : ℝ→ℝ) (u : ℝ)
    (hd : 0<d u) (dy : HasDerivAt y (-2*X) u) (dd : HasDerivAt d (y u) u)
    (e : H = y u ^2+4*X*d u) :
    HasDerivAt (fun v => prim X H (y v) (d v)) ((d u)^(-(5/2:ℝ))) u := by
  have bs := dd.sqrt hd.ne'
  have hp := sqrt_pos.mpr hd
  have B := ((dy.fun_div (bs.fun_pow 3) (by positivity)).add
    ((dy.fun_div bs hp.ne').const_mul (8*X/H))).const_mul (-2/(3*H))
  convert B using 1
  rw [Real.rpow_neg hd.le,show (5/2:ℝ)=(1/2:ℝ)*(5:ℕ) by norm_num,
    Real.rpow_mul_natCast hd.le,←sqrt_eq_rpow]
  norm_num
  have eq : H = y u ^2+4*X*(√(d u))^2 := by rw [sq_sqrt hd.le,e]
  field_simp
  rw [eq]
  ring

set_option maxHeartbeats 1600000 in
private theorem prim_end {X a h : ℝ} (ha : 0<a) (hb : a<h) (hx : 0≤X) :
    let H := (X+(a+h)^2)*(X+(h-a)^2)
    prim X H (h^2-a^2-X) (h^2) - prim X H (h^2-a^2+X) (a^2) =
      2*((a^3)⁻¹+(h^3)⁻¹)/(3*(X+(a+h)^2)) +
      4*(a⁻¹+h⁻¹)*(a+h)^2/(3*a*h*(X+(a+h)^2)^2) := by
  have hp := ha.trans hb
  have ht := sub_pos.mpr hb
  dsimp only [prim]
  rw [sqrt_sq hp.le,sqrt_sq ha.le]
  field_simp
  ring

theorem transverse_closed {μ b X : ℝ} (hm : 0<μ) (hb : 0<b) (hx : 0≤X) (n : ℕ) :
    let a := √(level μ b n)
    let h := √(level μ b (n+1))
    transverseI μ b X n =
      2*((a^3)⁻¹+(h^3)⁻¹)/(3*(X+(a+h)^2)) +
      4*(a⁻¹+h⁻¹)*(a+h)^2/(3*a*h*(X+(a+h)^2)^2) := by
  intro a h
  have hp : 0<level μ b n := by unfold level; positivity
  have hl : level μ b n < level μ b (n+1) := by
    unfold level
    push_cast
    linarith
  have ha : 0<a := sqrt_pos.mpr hp
  have eq : a^2=level μ b n := sq_sqrt hp.le
  have eh : h^2=level μ b (n+1) := sq_sqrt (hp.trans hl).le
  have lt : a<h := by dsimp [a,h]; exact sqrt_lt_sqrt hp.le hl
  let H := (X+(a+h)^2)*(X+(h-a)^2)
  have hh : 0<H := by have := ha.trans lt; have := sub_pos.mpr lt; dsimp [H]; positivity
  let y := fun u => h^2-a^2+X-2*X*u
  let d := transverseRate μ b X n
  have cd : Continuous d := by unfold d transverseRate; fun_prop
  have pos (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : 0<d u := by
    rw [uIcc_of_le zero_le_one] at hu
    unfold d transverseRate
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2),
      mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) hx,mul_nonneg hu.1 (sub_nonneg.mpr hl.le)]
  have hd (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v => prim X H (y v) (d v)) ((d u)^(-(5/2:ℝ))) u := by
    apply prim_deriv hh _ _ _ (pos u hu)
    · simpa only [y,mul_one,neg_mul] using ((hasDerivAt_id' u).const_mul (2*X)).const_sub (h^2-a^2+X)
    · have i := hasDerivAt_id' u
      convert ((((i.const_sub 1).mul_const (a^2)).add (i.mul_const (h^2))).add
        ((i.mul (i.const_sub 1)).mul_const X)) using 1
      · rw [eq,eh]; rfl
      · dsimp [y]; ring
    · unfold H y d transverseRate
      rw [←eq,←eh]
      ring
  have ci : ContinuousOn (fun u => (d u)^(-(5/2:ℝ))) (uIcc (0:ℝ) 1) :=
    cd.continuousOn.rpow_const (fun u hu => Or.inl (pos u hu).ne')
  unfold transverseI
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ci.intervalIntegrable]
  have e₀ : d 0=a^2 := by simp [d,transverseRate,eq]
  have e₁ : d 1=h^2 := by simp [d,transverseRate,eh]
  rw [e₀,e₁,show y 1=h^2-a^2-X by dsimp [y]; ring,show y 0=h^2-a^2+X by simp [y]]
  exact prim_end ha lt hx

/-- The second-order principal coefficient of an individual neighboring-level
contribution. This identity does not interchange a Laurent limit with a sum. -/
theorem transverse_partial_fractions {a h X : ℝ} (ha : 0<a) (hh : 0<h) (hx : 0<X)
    (C r b : ℝ) (n : ℕ) :
    let S := (a+h)^2
    let A := 2*((a^3)⁻¹+(h^3)⁻¹)/3
    let B := 4*(a⁻¹+h⁻¹)*S/(3*a*h)
    let J := fun x => A/(x+S)+B/(x+S)^2
    3*C*r*b^2*(n+1)*(J 0-J X)/X =
      3*C*r*b^2*(n+1)*(A/S+B/S^2)/(X+S) +
      (4*C*r*b^2*(n+1)*(a+h)/(a^2*h^2))/(X+S)^2 := by
  intro S A B J
  have hs : 0<S := by unfold S; positivity
  have e : 3*C*r*b^2*(n+1)*B/S = 4*C*r*b^2*(n+1)*(a+h)/(a^2*h^2) := by
    unfold B
    field_simp
    ring
  rw [←e]
  dsimp only [J,zero_add]
  field_simp
  ring

end UV.LateFinish
