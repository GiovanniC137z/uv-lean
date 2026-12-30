import UV.TorBubbleLimit

/-! The fixed-depth volume limit. The charged momentum and the probe
are on the same lattice and approach their continuum arguments together. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace UV.SoftMass.Torus
open EuclideanLattice

def mesh (d L m e : ℝ) (i : Fin 4) (Q x : DiracMomentum) :=
  term L m e i Q (cellPoint d x)

def meshCover (d L m e : ℝ) (x : DiracMomentum) :=
  e^2/(2*π)^4*exp (10*L*d)*(8*((m^2)⁻¹+(m^2)⁻¹))*exp (-(2*L)*‖x‖)

theorem mesh_integrable {L : ℝ} (hL : 0<L) (d m e : ℝ) :
    Integrable (meshCover d L m e) := by
  unfold meshCover
  apply Integrable.const_mul
  refine (integrable_fun_norm_addHaar (E:=DiracMomentum) volume
    (f:=fun r => exp (-(2*L)*r))).mpr ?_
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=3) (b:=2*L)
    (by norm_num) le_rfl (by positivity)
  norm_num at h
  simpa only [neg_mul] using h

theorem mesh_bound {L m d b : ℝ} (hL : 0<L) (hm : 0<m) (hd : 0<d) (hb : d≤b)
    (e : ℝ) (i : Fin 4) (Q x : DiracMomentum) :
    ‖mesh d L m e i Q x‖ ≤ meshCover b L m e x := by
  let y := cellPoint d x
  let z := y+Q
  have h5 : ‖x‖ ≤ ‖y‖ + 5*d := by
    have h := cell_point_distance hd x
    norm_num at h
    linarith only [h,norm_le_norm_sub_add x y]
  have hpair : |pair m i y z| ≤ 8*((m^2)⁻¹+(m^2)⁻¹) := by
    apply (pair_bound hm i y z).trans
    gcongr <;> exact le_add_of_nonneg_left (sq_nonneg _)
  have hexp : exp (-2*L*(‖y‖+‖z‖)) ≤ exp (10*L*b)*exp (-(2*L)*‖x‖) := by
    rw [←exp_add,exp_le_exp]
    have h : ‖x‖ ≤ ‖y‖+‖z‖+5*b := by linarith only [h5,hb,norm_nonneg z]
    linarith only [mul_le_mul_of_nonneg_left h hL.le]
  rw [mesh,term,Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (by positivity : 0<(2*π)^4),abs_of_pos (exp_pos _)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hpair (abs_nonneg _)
    (by positivity)).trans_eq (by unfold meshCover;ring)

theorem mesh_meas (d L m e : ℝ) (i : Fin 4) (Q : DiracMomentum) :
    Measurable (mesh d L m e i Q) :=
  (term_measurable L m e i Q).comp (cell_point_measurable _)

theorem mesh_sum {L m d : ℝ} (hL : 0<L) (hm : 0<m) (hd : 0<d)
    (e : ℝ) (i : Fin 4) (Q : DiracMomentum) :
    HasSum (fun k : Index 4 => d^4*term L m e i Q (gridPoint d k)) (∫ x,mesh d L m e i Q x) :=
  grid_integral hd (term L m e i Q) ((mesh_integrable hL d m e).mono'
    (mesh_meas _ _ _ _ _ _).aestronglyMeasurable
    (ae_of_all _ (mesh_bound hL hm hd le_rfl e i Q)))

theorem bubble_sum {L m : ℝ} (hL : 0<L) (hm : 0<m) (e : ℝ) (i : Fin 4)
    (Q : DiracMomentum) :
    Summable (fun k : Index 4 => term L m e i Q (gridPoint 1 k)) := by
  simpa using (mesh_sum hL hm zero_lt_one e i Q).summable
