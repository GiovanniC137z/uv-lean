import UV.MeasuredFinishPair
/-! A rational lower certificate for the observed pair dispersion.
The tangent to 1/s at each midpoint avoids logarithm rounding. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real
open DiracTransfer

def pairLower (a b l : ℝ) := (1+2/b)*l*(1-b*(b-4)/1984)^2 * (2*(b-a)/(a+b))

theorem pair_piece {a b l : ℝ} (ha : 4<a) (hb : a<b) (hmax : b≤28)
    (hl : 0≤l) (h : l^2≤1-4/a) :
    pairLower a b l ≤ ∫ s in a..b, openPair s := by
  have apos : 0<a := by linarith
  have bpos := apos.trans hb
  let u := 1-b*(b-4)/1984
  have hu : 0≤u := by dsimp [u]; nlinarith
  let C := (1+2/b)*l*u^2
  have hC : 0≤C := by unfold C; positivity
  let G := fun x => C*4/(a+b)^2*((a+b)*x - x^2/2)
  let g := fun x => C*4/(a+b)^2*(a+b-x)
  have d (x : ℝ) (_ : x∈Set.uIcc a b) : HasDerivAt G (g x) x := by
    convert (((hasDerivAt_id' x).const_mul (a+b)).sub
      (((hasDerivAt_id' x).pow 2).div_const 2)).const_mul (C*4/(a+b)^2) using 1
    dsimp [g]; ring
  have cg : Continuous g := by unfold g; fun_prop
  have e : pairLower a b l=∫ x in a..b, g x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (cg.intervalIntegrable _ _)]
    change C*(2*(b-a)/(a+b))=G b-G a
    dsimp [G]; field_simp; ring
  rw [e]
  have hi : IntervalIntegrable openPair volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact open_pair_integrable.mono_set (fun _ hx => ha.trans hx.1)
  apply intervalIntegral.integral_mono_on hb.le (cg.intervalIntegrable _ _) hi
  intro x hx
  have xpos := apos.trans_le hx.1
  have lx := ha.trans_le hx.1
  have h1 : 1+2/b ≤ 1+2/x := by gcongr; exact hx.2
  have h2 : l ≤ √(1-4/x) := by
    apply le_sqrt_of_sq_le
    exact h.trans (sub_le_sub_left (by gcongr; exact hx.1) _)
  have h3 : u^2≤ballMark (√(x*(x/4-1)))^2 := by
    apply (sq_le_sq₀ hu _).mpr
    · apply le_trans _ (mark_lower _)
      rw [sq_sqrt (mul_nonneg xpos.le (by linarith))]
      unfold u; nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤b+x-4 by linarith)]
    · apply le_trans _ (mark_lower _)
      rw [sq_sqrt (mul_nonneg xpos.le (by linarith))]
      nlinarith [hx.2]
  calc
    g x ≤ C/x := by
      dsimp [g]
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) xpos]
      nlinarith [mul_nonneg hC (sq_nonneg (a+b-2*x))]
    _ ≤ openPair x := by
      unfold openPair C
      gcongr

set_option maxHeartbeats 1200000 in
theorem open_pair_certificate :
    108/100 < ∫ s in Ioi 4, openPair s := by
  have i {a b : ℝ} (h : 4<a) (k : a<b) : IntervalIntegrable openPair volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le k.le]
    exact open_pair_integrable.mono_set (fun _ hx => h.trans hx.1)
  have step {a b : ℝ} (ha : 5<a) (hb : a<b) :
      (∫ s in (5:ℝ)..b, openPair s) =
        (∫ s in (5:ℝ)..a, openPair s) + ∫ s in a..b, openPair s :=
    (intervalIntegral.integral_add_adjacent_intervals (i (by norm_num) ha) (i (by linarith) hb)).symm
  have p1 := pair_piece (a:=5) (b:=7) (l:=44/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p2 := pair_piece (a:=7) (b:=10) (l:=65/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p3 := pair_piece (a:=10) (b:=14) (l:=77/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p4 := pair_piece (a:=14) (b:=18) (l:=84/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p5 := pair_piece (a:=18) (b:=22) (l:=88/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p6 := pair_piece (a:=22) (b:=26) (l:=90/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p7 := pair_piece (a:=26) (b:=28) (l:=90/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le (b:=(∫ s in (5:ℝ)..28, openPair s)) ?_ ?_
  · rw [step (a:=26) (by norm_num) (by norm_num),step (a:=22) (by norm_num) (by norm_num),
      step (a:=18) (by norm_num) (by norm_num),step (a:=14) (by norm_num) (by norm_num),
      step (a:=10) (by norm_num) (by norm_num),step (a:=7) (by norm_num) (by norm_num)]
    norm_num [pairLower] at p1 p2 p3 p4 p5 p6 p7
    linarith
  · rw [intervalIntegral.integral_of_le (by norm_num : (5:ℝ)≤28)]
    exact setIntegral_mono_set open_pair_integrable
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => open_pair_nonneg hx.le)
      (Filter.Eventually.of_forall fun _ hx => lt_trans (by norm_num : (4:ℝ)<5) hx.1)

theorem physical_open_soft :
    1.08 < 12*π^2 * ∫ s in Ioi (4:ℝ),
      ((1+2/s)/(12*π^2) * √(1-4/s) * (lightMark 1 1 (-s))^2)/s := by
  rw [←integral_const_mul]
  apply lt_of_eq_of_lt (by norm_num : (1.08:ℝ)=108/100)
  apply lt_of_lt_of_eq open_pair_certificate
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [lightMark,show -s*(1+ -s/(4*(1:ℝ)^2)) = s*(s/4-1) by ring,one_mul]
  unfold openPair
  field_simp

end UV.MeasuredFinish
