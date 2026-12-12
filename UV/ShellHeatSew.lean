import UV.ShellHeatPower

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

variable {j : ℕ} (i : Fin n) {d t u : ℝ}
def times : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) 1))

instance : SigmaFinite times := by unfold times; infer_instance

theorem ae_time : ∀ᵐ p ∂times, 0 < p.1 ∧ p.2 ∈ Ioo (0:ℝ) 1 := by
  rw [times,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)

def reduced (j : ℕ) (d : ℝ) (p : ℝ × ℝ) :=
  exp (-d*p.1)/p.1^3 * arcs K i j (d*p.1) p.2

theorem reduced_meas (j : ℕ) (d : ℝ) : Measurable (reduced K i j d) :=
  (show Measurable (fun p : ℝ × ℝ => exp (-d*p.1)/p.1^3) by fun_prop).mul
    ((arcs_meas K i j).comp (show Measurable (fun p : ℝ × ℝ => (d*p.1,p.2)) by fun_prop))

theorem reduced_iff (hd : 0 < d) (hj : 0 < j) :
    Integrable (reduced K i j d) times ↔ 2+(n:ℝ)/2 < j := by
  rw [← cost_iff K i hd hj,times,integrable_prod_iff (reduced_meas K i j d).aestronglyMeasurable]
  have hh : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Integrable
      (fun u => reduced K i j d (t,u)) (volume.restrict (Ioo (0:ℝ) 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (arcs_int K i hj (mul_pos hd ht)).const_mul (exp (-d*t)/t^3)
  rw [and_iff_right hh]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold cost traceCost
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact Real.norm_of_nonneg (mul_nonneg (div_nonneg (exp_pos _).le (pow_nonneg
    (show 0 < t from ht).le _)) (arcs_pos K i _ (mul_pos hd ht) hu))

def block (j : ℕ) (d : ℝ) (p : ℝ × ℝ) (X : ℝ) :=
  p.1⁻¹*exp (-d*p.1)*h p.2 * exp (-(p.1*h p.2)*X) *
    M K i j (d*p.1*p.2) (d*p.1*(1-p.2))

def sewn (j : ℕ) (d : ℝ) (w : (ℝ × ℝ) × V 4) := block K i j d w.1 (‖w.2‖^2)

theorem sewn_meas (j : ℕ) (d : ℝ) : Measurable (sewn K i j d) := by
  have hm := (M_meas K i j).comp (show Measurable (fun w : (ℝ × ℝ) × V 4 =>
    (d*w.1.1*w.1.2,d*w.1.1*(1-w.1.2))) by fun_prop)
  unfold sewn block
  exact Measurable.mul (by unfold h; fun_prop) hm

theorem block_pos (j : ℕ) (hd : 0 < d) (ht : 0 < t) (hu : u ∈ Ioo (0:ℝ) 1) (X : ℝ) :
    0 ≤ block K i j d (t,u) X := by
  have := hpos hu
  exact mul_nonneg (by dsimp; positivity) (M_pos K i (mul_pos (mul_pos hd ht) hu.1)
    (mul_pos (mul_pos hd ht) (sub_pos.mpr hu.2)))

theorem sew_gaussian (j : ℕ) (hd : 0 < d) (ht : 0 < t) (hu : u ∈ Ioo (0:ℝ) 1) :
    Integrable (fun Q : V 4 => sewn K i j d ((t,u),Q)) ∧
    (∫ Q : V 4, ‖sewn K i j d ((t,u),Q)‖) = π^2 * reduced K i j d (t,u) := by
  have hh := hpos hu
  have hn := mul_pos ht hh
  have hg : (∫ Q : V 4,exp (-(t*h u)*‖Q‖^2)) = (π/(t*h u))^2 := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hn,finrank_euclideanSpace_fin]
    norm_num
  have hi : Integrable (fun Q : V 4 => exp (-(t*h u)*‖Q‖^2)) := by
    by_contra hbad
    rw [integral_undef hbad] at hg
    exact (by positivity : 0 < (π/(t*h u))^2).ne hg
  constructor
  · exact (hi.const_mul (t⁻¹*exp (-d*t)*h u)).mul_const (M K i j (d*t*u) (d*t*(1-u)))
  · have hnorm (Q : V 4) : ‖sewn K i j d ((t,u),Q)‖ = sewn K i j d ((t,u),Q) :=
      Real.norm_of_nonneg (block_pos K i j hd ht hu _)
    simp only [hnorm]
    simp only [sewn,block,reduced,arcs]
    rw [integral_mul_const,integral_const_mul,hg]
    field_simp

theorem joint (hd : 0 < d) (hj : 0 < j) :
    Integrable (sewn K i j d) (times.prod volume) ↔ 2+(n:ℝ)/2 < j := by
  rw [integrable_prod_iff (sewn_meas K i j d).aestronglyMeasurable, ← reduced_iff K i hd hj]
  have hf : ∀ᵐ p ∂times, Integrable (fun Q => sewn K i j d (p,Q)) :=
    ae_time.mono fun p hp => (sew_gaussian K i j hd hp.1 hp.2).1
  rw [and_iff_right hf]
  have he : (fun p => ∫ Q, ‖sewn K i j d (p,Q)‖) =ᵐ[times]
      fun p => π^2 * reduced K i j d p :=
    ae_time.mono fun p hp => (sew_gaussian K i j hd hp.1 hp.2).2
  rw [integrable_congr he]
  constructor
  · intro hi
    apply (hi.const_mul ((π^2)⁻¹ : ℝ)).congr
    filter_upwards with p
    field_simp
  exact fun hi => hi.const_mul _

end UV.ShellHeat
