import UV.TorBubbleDensity

/-! A single integrable majorant for the full mesh, including the
cells at the origin and at the shifted pole. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace UV.SoftMass.Torus
open EuclideanLattice

theorem pair_bound {m : ℝ} (hm : 0<m) (i : Fin 4) (k l : DiracMomentum) :
    |pair m i k l| ≤ 8*((‖k‖^2+m^2)⁻¹+(‖l‖^2+m^2)⁻¹) := by
  have hk : |k i| ≤ ‖k‖ := by simpa using PiLp.norm_apply_le k i
  have hl : |l i| ≤ ‖l‖ := by simpa using PiLp.norm_apply_le l i
  have ha : |2*k i*l i| ≤ 2*‖k‖*‖l‖ := by
    rw [abs_mul,abs_mul,abs_of_pos two_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num)) hl (abs_nonneg _) (by positivity)
  rw [pair,abs_div,abs_of_pos (by positivity : 0<(‖k‖^2+m^2)*(‖l‖^2+m^2)),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*((‖k‖*‖l‖+m^2)+2*‖k‖*‖l‖) := by
      gcongr
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_real_inner_le_norm k l) (le_of_eq (abs_of_nonneg (sq_nonneg m))))) ha)
    _ ≤ 8*((‖k‖^2+m^2)+(‖l‖^2+m^2)) := by
      nlinarith only [sq_nonneg (‖k‖-‖l‖),sq_nonneg m,sq_nonneg ‖k‖,sq_nonneg ‖l‖]
    _ = _ := by field_simp;ring

def weight (m : ℝ) (Q : DiracMomentum) := 2+2*((5+‖Q‖)/m)^2

theorem denominator {m L : ℝ} (hm : 0<m) (hL : 0<L) {x : DiracMomentum}
    (hx : x ≠ 0) (Q y : DiracMomentum) (h : ‖x‖ ≤ ‖y‖+(5+‖Q‖)*L) :
    (‖y‖^2+(L*m)^2)⁻¹ ≤ weight m Q/‖x‖^2 := by
  have hp := norm_pos_iff.mpr hx
  rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,weight]
  calc
    _ ≤ (‖y‖+(5+‖Q‖)*L)^2 := by gcongr
    _ ≤ 2*‖y‖^2+2*((5+‖Q‖)*L)^2 := by nlinarith only [sq_nonneg (‖y‖-(5+‖Q‖)*L)]
    _ = 2*‖y‖^2 + 2*((5+‖Q‖)/m)^2*(L*m)^2 := by field_simp
    _ ≤ _ := by nlinarith only [sq_nonneg (L*m),mul_nonneg (sq_nonneg ((5+‖Q‖)/m)) (sq_nonneg ‖y‖)]

def cover (m e : ℝ) (Q x : DiracMomentum) :=
  (e^2/(2*π)^4*exp 10*16*weight m Q)*(exp (-2*‖x‖)/‖x‖^2)

theorem cover_integrable (m e : ℝ) (Q : DiracMomentum) : Integrable (cover m e Q) := by
  unfold cover
  apply Integrable.const_mul
  refine (integrable_fun_norm_addHaar (E:=DiracMomentum) volume
    (f:=fun r => exp (-2*r)/r^2)).mpr ?_
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul]
  apply ((radial_integrable (L:=1/2) (by norm_num) 0).const_mul (2:ℝ)).congr
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with r hr
  have h : 0 < r := hr
  rw [radial,show -4*(1/2:ℝ)*r= -2*r by ring]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
  field_simp

theorem sample_bound {m L : ℝ} (hm : 0<m) (hL : 0<L) (h1 : L ≤ 1)
    (e : ℝ) (i : Fin 4) (Q : DiracMomentum) {x : DiracMomentum} (hx : x ≠ 0) :
    ‖sample L m e i Q x‖ ≤ cover m e Q x := by
  let y := cellPoint L x
  let z := y+L • Q
  have h5 : ‖x‖ ≤ ‖y‖ + 5*L := by
    have h := cell_point_distance hL x
    norm_num at h
    linarith only [h,norm_le_norm_sub_add x y]
  have hy : ‖x‖ ≤ ‖y‖+(5+‖Q‖)*L := by nlinarith [norm_nonneg Q]
  have hz : ‖x‖ ≤ ‖z‖+(5+‖Q‖)*L := by
    have he := norm_le_norm_sub_add y z
    rw [show y-z= -(L • Q) by unfold z;abel,norm_neg,norm_smul,Real.norm_of_nonneg hL.le] at he
    linarith
  have hpair : |pair (L*m) i y z| ≤ 8*(weight m Q/‖x‖^2+weight m Q/‖x‖^2) :=
    (pair_bound (mul_pos hL hm) i y z).trans (mul_le_mul_of_nonneg_left
      (add_le_add (denominator hm hL hx Q y hy) (denominator hm hL hx Q z hz)) (by norm_num))
  have hexp : exp (-2*1*(‖y‖+‖z‖)) ≤ exp 10*exp (-2*‖x‖) := by
    rw [←exp_add,exp_le_exp]
    linarith only [h1,h5,norm_nonneg z]
  rw [sample,term,Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by positivity : 0<(2*π)^4),abs_of_pos (exp_pos _)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hpair (abs_nonneg _)
    (by positivity)).trans_eq (by unfold cover;ring)

end UV.SoftMass.Torus
