import UV.NeutralTipGridClock
import UV.NeutralTipHeatIncrement
import UV.NeutralTipRadialResolvent

/-! Product formula for the bounded radial potential on the quartic Friedrichs domain. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology
open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation
open private remFun remainder_bound from UV.NeutralTipHeatIncrement
private abbrev Op := RadialL2→L[ℂ]RadialL2
private abbrev G := complexNeutralGreen
private abbrev P := neutralFriedrichsHeat
private abbrev F (R : Op) (h : ℝ) := cfc (inverseHeat h) R
private local instance : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h => by
  have h1 := neutral_prepared_mode_unit
  rw [h,norm_zero] at h1
  norm_num at h1⟩⟩

private theorem heat_bounds {h : ℝ} (hh : 0<h) {x : ℝ} (hx : 0≤x) :
    0 ≤ inverseHeat h x ∧ inverseHeat h x < 1 ∧
    0 ≤ h/(1-inverseHeat h x)-x ∧ h/(1-inverseHeat h x)-x ≤ h := by
  rcases hx.eq_or_lt with rfl | pos
  · simpa [inverseHeat,expNegInvGlue.zero] using hh.le
  rw [inverseHeat_positive_energy pos hh,neg_div]
  have d := div_pos hh pos
  have a := exp_lt_one_iff.mpr (neg_neg_of_pos d)
  refine ⟨(exp_pos _).le,a, sub_nonneg.mpr ((le_div_iff₀ (sub_pos.mpr a)).mpr ?_),
    sub_le_iff_le_add.mpr ((div_le_iff₀ (sub_pos.mpr a)).mpr ?_)⟩
  · have b := mul_le_mul_of_nonneg_left (add_one_le_exp (-(h/x))) pos.le
    field_simp at b
    linarith
  · rw [exp_neg]
    have b := add_one_le_exp (h/x)
    field_simp
    field_simp at b
    nlinarith

private theorem heat_norm {h : ℝ} (hh : 0<h) {R : Op} (hr : 0 ≤ R) :
    ‖F R h‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x hx
  obtain ⟨a,b,_⟩ := heat_bounds hh (spectrum_nonneg_of_nonneg hr hx)
  rw [Real.norm_of_nonneg a]
  exact b.le

private theorem discrete_inverse {h : ℝ} (hh : 0<h) :
    ∃ L : Op, (1-P h)*L=h • (1:Op) ∧ ‖L-G‖≤h := by
  let f := fun x => h/(1-inverseHeat h x)
  have sa := complex_neutral_green_isPositive.isSelfAdjoint
  have bd := fun x (hx : x∈spectrum ℝ G) => heat_bounds hh (spectrum_nonneg_of_nonneg
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive) hx)
  have cf : ContinuousOn f (spectrum ℝ G) := continuousOn_const.div
    (continuousOn_const.sub (UV.SeamResummed.heat_diff h).continuous.continuousOn)
    (fun x hx => (sub_pos.mpr (bd x hx).2.1).ne')
  have cp := (UV.SeamResummed.heat_diff h).continuous.continuousOn (s:=spectrum ℝ G)
  refine ⟨cfc f G,?_,?_⟩
  · change (1-cfc (inverseHeat h) G)*cfc f G=_
    rw [←cfc_const_one ℝ G sa,←cfc_sub (fun _ => (1:ℝ)) (inverseHeat h) G continuousOn_const cp,
      ←cfc_mul _ _ G (continuousOn_const.sub cp) cf]
    refine Eq.trans (b:=cfc (fun _ => h) G) (cfc_congr ?_) ?_
    · intro x hx
      exact mul_div_cancel₀ _ (sub_pos.mpr (bd x hx).2.1).ne'
    rw [cfc_const h G sa,Algebra.algebraMap_eq_smul_one,cfc_const_one ℝ G sa]
  · have eqn : cfc f G-G=cfc (fun x => f x-x) G := by
      rw [cfc_sub f (fun x : ℝ => x) G cf continuousOn_id,cfc_id' ℝ G sa]
    rw [eqn]
    apply norm_cfc_le hh.le
    intro x hx
    rw [Real.norm_of_nonneg (bd x hx).2.2.1]
    exact (bd x hx).2.2.2

private theorem heat_smooth {h : ℝ} (hh : 0<h) {R : Op} (hr : 0 ≤ R) :
    ‖R*(1-F R h)‖≤h ∧ ‖R*(R*(1-F R h))-h • R‖≤h^2/2 := by
  have sa := IsSelfAdjoint.of_nonneg hr
  let k := fun x => 1-inverseHeat h x
  have ch := (UV.SeamResummed.heat_diff h).continuous.continuousOn (s:=spectrum ℝ R)
  have ck : ContinuousOn k (spectrum ℝ R) := continuousOn_const.sub ch
  have eq : cfc k R=1-F R h := by
    unfold k
    rw [cfc_sub (fun _ => 1) (inverseHeat h) R continuousOn_const ch,cfc_const_one ℝ R sa]
  have e1 : cfc (fun x => x*k x) R=R*(1-F R h) := by
    rw [cfc_mul (fun x : ℝ => x) k R continuousOn_id ck,cfc_id' ℝ R sa,eq]
  constructor
  · rw [←e1]
    apply norm_cfc_le hh.le
    intro x hx
    have pos := spectrum_nonneg_of_nonneg hr hx
    have b := heat_bounds hh pos
    have p : 0<k x := sub_pos.mpr b.2.1
    rw [Real.norm_of_nonneg (mul_nonneg pos p.le)]
    exact (le_div_iff₀ p).mp (sub_nonneg.mp b.2.2.1)
  · have e2 : cfc (fun x => x*(x*k x)-h*x) R=R*(R*(1-F R h))-h • R := by
      rw [cfc_sub (fun x => x*(x*k x)) (fun x => h*x) R
        (continuousOn_id.mul (continuousOn_id.mul ck)) (continuousOn_const.mul continuousOn_id),
        cfc_mul (fun x : ℝ => x) (fun x => x*k x) R continuousOn_id (continuousOn_id.mul ck),e1,
        cfc_id' ℝ R sa,cfc_const_mul_id h R sa]
    rw [←e2]
    apply norm_cfc_le (by positivity)
    intro x hx
    rw [show x*(x*k x)-h*x = -remFun h x by unfold k remFun; ring,norm_neg]
    exact remainder_bound hh (spectrum_nonneg_of_nonneg hr hx)

private theorem heat_pow {h : ℝ} (hh : 0<h) {R : Op} (hr : 0 ≤ R) {n : ℕ} (hn : 0<n) :
    (F R h)^n=F R (n*h) := by
  unfold F
  rw [←cfc_pow (inverseHeat h) n R (UV.SeamResummed.heat_diff h).continuous.continuousOn]
  apply cfc_congr
  intro x hx
  rcases (spectrum_nonneg_of_nonneg hr hx).eq_or_lt with rfl|hp
  · simp [inverseHeat,expNegInvGlue.zero,hn.ne']
  change inverseHeat h x ^ n = _
  rw [inverseHeat_positive_energy hp hh,inverseHeat_positive_energy hp (by positivity),←Real.exp_nat_mul]
  congr 1
  ring

private theorem telescope (A B X : Op) (a : ‖A‖≤1) (b : ‖B‖≤1) (n : ℕ) :
    ‖A^n*X-X*B^n‖ ≤ n*‖A*X-X*B‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A,pow_succ' B,show A*A^n*X-X*(B*B^n)=
      A*(A^n*X-X*B^n)+(A*X-X*B)*B^n by noncomm_ring,Nat.cast_succ,add_mul,one_mul]
    apply (norm_add_le ..).trans
    refine add_le_add (((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) a)).trans ih)
      ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) ?_))
    exact (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) b)

private abbrev splitStep (M : Op) (h : ℝ) := (1-h • M)*P h

set_option maxHeartbeats 800000 in
private theorem split_bound {h : ℝ} (hh : 0<h) {M R : Op}
    (hr : 0 ≤ R) (rel : G*(1-M*R)=R) (hc : ‖splitStep M h‖≤1) {n : ℕ} (hn : 0<n) :
    ‖(splitStep M h)^n*(R*R) - (R*R)*F R (n*h)‖ ≤
      h*‖1-M*R‖*‖R‖ + n*(h*‖1-M*R‖*h+h^2/2+h*(‖M‖*(h*‖1-M*R‖+h*‖1-M*R‖)*‖R‖)) +
      h*‖1-M*R‖*‖R‖ := by
  obtain ⟨L,hl,bd⟩ := discrete_inverse hh
  let K : Op := 1-M*R
  let Y := L*K
  let A := splitStep M h
  let B := F R h
  have yb : ‖Y-R‖ ≤ h*‖K‖ := by
    rw [show Y-R=(L-G)*K by rw [sub_mul,rel]]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
  have ystep : P h*Y=Y-h • K := by
    rw [←mul_assoc,show P h*L=L-h • (1:Op) by rw [sub_mul,one_mul] at hl; rw [←hl]; abel,
      sub_mul,smul_mul_assoc,one_mul]
  have ae : A*Y=Y-h • (1:Op)-h • (M*((Y-R)-h • K)) := by
    change (1-h • M)*_ * _=_
    rw [mul_assoc,ystep,sub_mul,one_mul,smul_mul_assoc,mul_sub,mul_sub,mul_sub,mul_smul_comm]
    unfold K
    simp only [smul_sub]
    abel
  have ab : A*(Y*R)-(Y*R)*B =
      (Y-R)*(R*(1-B)) + (R*(R*(1-B))-h • R) - h • (M*((Y-R)-h • K)*R) := by
    rw [←mul_assoc,ae,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul]
    noncomm_ring
  have err : ‖A*(Y*R)-(Y*R)*B‖ ≤
      h*‖K‖*h+h^2/2+h*(‖M‖*(h*‖K‖+h*‖K‖)*‖R‖) := by
    rw [ab]
    apply (norm_sub_le ..).trans
    apply add_le_add
    · apply (norm_add_le ..).trans
      exact add_le_add ((norm_mul_le ..).trans
        (mul_le_mul yb (heat_smooth hh hr).1 (norm_nonneg _) (by positivity))) (heat_smooth hh hr).2
    · rw [norm_smul,Real.norm_of_nonneg hh.le]
      apply mul_le_mul_of_nonneg_left _ hh.le
      apply (norm_mul_le ..).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (norm_mul_le ..).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_sub_le ..).trans
      rw [norm_smul,Real.norm_of_nonneg hh.le]
      exact add_le_add yb le_rfl
  have cf := heat_norm hh hr
  have near : ‖(Y-R)*R‖≤h*‖K‖*‖R‖ :=
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right yb (norm_nonneg _))
  rw [←heat_pow hh hr hn]
  change ‖A^n*(R*R)-(R*R)*B^n‖ ≤ _
  rw [show A^n*(R*R)-(R*R)*B^n = -(A^n*((Y-R)*R))+(A^n*(Y*R)-(Y*R)*B^n)+(Y-R)*R*B^n
    by noncomm_ring]
  apply (norm_add_le ..).trans
  apply add_le_add
  · apply (norm_add_le ..).trans
    rw [norm_neg]
    apply add_le_add
    · exact ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) hc)))).trans near
    exact (telescope A B (Y*R) hc cf n).trans (mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _))
  exact ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _)
    ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) cf)))).trans near

/-- The discrete, left-multiplied heat converges uniformly on the twice
smoothed core. No operator commutation is imposed on the interaction. -/
theorem neutral_radial_split_core {R M : RadialL2→L[ℂ]RadialL2} {t : ℝ} (ht : 0<t)
    (hr : 0 ≤ R) (rel : complexNeutralGreen*(1-M*R)=R)
    (hc : ∀ᶠ n : ℕ in atTop, ‖(1-(t/n) • M)*neutralFriedrichsHeat (t/n)‖≤1) :
    Tendsto (fun n : ℕ => ((1-(t/n) • M)*neutralFriedrichsHeat (t/n))^n*(R*R)) atTop
      (𝓝 ((R*R)*cfc (inverseHeat t) R)) := by
  let K := ‖1-M*R‖
  let C := t*K*‖R‖+t^2*(K+1/2+‖M‖*(K+K)*‖R‖)+t*K*‖R‖
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [hc,eventually_gt_atTop (0:ℕ)] with n hc' hn
  have e := split_bound (div_pos ht (Nat.cast_pos.mpr hn)) hr rel hc' hn
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'] at e
  refine e.trans (le_of_eq ?_)
  dsimp [C,K]
  field_simp

end UV.OpticalPairVolume
