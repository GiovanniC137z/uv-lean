import UV.TorBubbleTensor

/-! The same inverse order also controls every transverse component
from above. We sample one positive majorant for all entries. -/
noncomputable section
open MeasureTheory Real Set Filter
namespace UV.SoftMass.Torus
open EuclideanLattice

def shape (m e : ℝ) (Q y : DiracMomentum) :=
  e^2/(2*π)^4 * exp (-2*‖y‖) *
    (8*((‖y‖^2+m^2)⁻¹+(‖y+Q‖^2+m^2)⁻¹))

def env (d m e : ℝ) (Q : DiracMomentum) (k : Index 4) :=
  d^2 * shape (d*m) e (d • Q) (gridPoint d k)

theorem env_pos (d m e : ℝ) (Q : DiracMomentum) (k : Index 4) : 0 ≤ env d m e Q k := by
  unfold env shape
  positivity

theorem env_eq {d : ℝ} (hd : 0 < d) (m e : ℝ) (Q : DiracMomentum) (k : Index 4) :
    let y := gridPoint 1 k
    env d m e Q k = e^2/(2*π)^4 * exp (-2*d*‖y‖) *
      (8*((‖y‖^2+m^2)⁻¹+(‖y+Q‖^2+m^2)⁻¹)) := by
  have h : gridPoint d k = d • gridPoint 1 k := by ext a;simp [gridPoint]
  have hx (x : DiracMomentum) : (d*‖x‖)^2+(d*m)^2 = d^2*(‖x‖^2+m^2) := by ring
  dsimp only
  rw [env,shape,h,←smul_add,norm_smul,norm_smul,Real.norm_of_nonneg hd.le,
    hx,hx,←mul_assoc (-2:ℝ) d,mul_inv,mul_inv]
  field_simp

theorem env_dominates {m L d : ℝ} (hm : 0<m) (hd : 0<d) (h : d ≤ L)
    (e : ℝ) (Q : DiracMomentum) (k : Index 4) (i j : Fin 4) :
    |tensor L m e Q k i j| ≤ env d m e Q k := by
  rw [env_eq hd]
  let y := gridPoint 1 k
  dsimp only [tensor]
  rw [abs_mul,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by positivity : 0<(2*π)^4),abs_of_pos (exp_pos _)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    (spin_resolved hm i j y (y+Q)) (abs_nonneg _) (by positivity)
  have hL := hd.trans_le h
  linarith only [mul_nonneg hL.le (norm_nonneg (y+Q)),mul_le_mul_of_nonneg_right h (norm_nonneg y)]

theorem shape_bound {m d : ℝ} (hm : 0<m) (hd : 0<d) (h1 : d ≤ 1)
    (e : ℝ) (Q : DiracMomentum) {x : DiracMomentum} (hx : x ≠ 0) :
    ‖shape (d*m) e (d • Q) (cellPoint d x)‖ ≤ cover m e Q x := by
  let y := cellPoint d x
  let z := y+d • Q
  have h5 : ‖x‖ ≤ ‖y‖ + 5*d := by
    have h := cell_point_distance hd x
    norm_num at h
    linarith only [h,norm_le_norm_sub_add x y]
  have hy : ‖x‖ ≤ ‖y‖+(5+‖Q‖)*d := by nlinarith [norm_nonneg Q]
  have hz : ‖x‖ ≤ ‖z‖+(5+‖Q‖)*d := by
    have he := norm_le_norm_sub_add y z
    rw [show y-z= -(d • Q) by unfold z;abel,norm_neg,norm_smul,Real.norm_of_nonneg hd.le] at he
    linarith
  have hp := mul_le_mul_of_nonneg_left (add_le_add
    (denominator hm hd hx Q y hy) (denominator hm hd hx Q z hz)) (by norm_num : (0:ℝ)≤8)
  have hexp : exp (-2*‖y‖) ≤ exp 10*exp (-2*‖x‖) := by
    rw [←exp_add,exp_le_exp]
    linarith only [h1,h5]
  rw [shape,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hp (by positivity)
    (by positivity)).trans_eq (by unfold cover;ring)

def major (m e : ℝ) (Q : DiracMomentum) := ∫ x, cover m e Q x

theorem env_bound {m d : ℝ} (hm : 0<m) (hd : 0<d) (h1 : d≤1) (e : ℝ) (Q : DiracMomentum) :
    Summable (env d m e Q) ∧
      (∑' k,env d m e Q k) ≤ major m e Q / d^2 := by
  let f := fun x => shape (d*m) e (d • Q) (cellPoint d x)
  have hf : Measurable f := (show Measurable (shape (d*m) e (d • Q)) by
    unfold shape;fun_prop).comp (cell_point_measurable d)
  have hb : ∀ᵐ x ∂volume, ‖f x‖ ≤ cover m e Q x := by
    have hnz : ∀ᵐ x : DiracMomentum ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hnz] with x hx
    exact shape_bound hm hd h1 e Q hx
  have hi := (cover_integrable m e Q).mono' hf.aestronglyMeasurable hb
  have hs : HasSum (env d m e Q) ((∫ x, f x)/d^2) := by
    have h := (grid_integral hd (shape (d*m) e (d • Q)) hi).div_const (d^2)
    exact h.congr_fun (fun k => by rw [env];field_simp)
  rw [hs.tsum_eq]
  refine ⟨hs.summable,div_le_div_of_nonneg_right ?_ (sq_nonneg d)⟩
  exact integral_mono_ae hi (cover_integrable _ _ _) (hb.mono fun x h => (le_abs_self _).trans h)

end UV.SoftMass.Torus
