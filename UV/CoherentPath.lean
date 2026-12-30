import UV.CoherentAssemble

/-! Compute the joint characteristic directly on the full independent product. Every transition, the ordering and the energy factor can therefore be checked independently. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



def path (w : ℝ) (t : Fin (h+1) → ℝ) (k z : Fin (h+1) → Space n) :=
  ∏ i,phase (k i) (visits w t z i)
def expectation (w : ℝ) (t : Fin (h+1) → ℝ) (k : Fin (h+1) → Space n) :=
  ∫ z,path w t k z ∂innovations w (h+1) n

theorem path_int (hw : 0<w) {t : Fin (h+1) → ℝ} (ht : StrictMono t)
    (k : Fin (h+1) → Space n) : Integrable (path w t k) (innovations w (h+1) n) := by
  letI := stationary_probability hw n
  letI : IsProbabilityMeasure (innovations w (h+1) n) := by unfold innovations;infer_instance
  have hm : Measurable (path w t k) := by
    unfold path
    apply Finset.measurable_prod
    intro i _
    exact (show Measurable (phase (k i)) by unfold phase;fun_prop).comp
      (same_law hw ht n i).measurable
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with z
  simp [path,norm_prod,norm_phase]

theorem merge_path (hw : 0<w) {t : Fin (h+2) → ℝ} (ht : StrictMono t)
    (k : Fin (h+2) → Space n) (z : Fin (h+1) → Space n) :
    (∫ x,path w t k (assemble w (gap t) (x,z)) ∂stationary w n) =
      (exp (-(spread w (gap t)*‖k 0‖^2)/(4*w)):ℂ)*path w (tail t) (merge w t k) z := by
  have e (x : Space n) : path w t k (assemble w (gap t) (x,z)) =
      phase (k 0) (stepPosition w (gap t) (z 0) x) * path w (tail t) (tail k) z := by
    rw [path,Fin.prod_univ_succ,first]
    unfold path
    simp_rw [visits,Fin.cons_succ,assemble_rebase hw (gap_pos ht).le]
    rfl
  simp_rw [e]
  rw [integral_mul_const,innovation hw (gap_pos ht).le]
  have he : path w (tail t) (merge w t k) z =
      phase (drift w (gap t) • k 0) (z 0)*path w (tail t) (tail k) z := by
    rw [path,Fin.prod_univ_succ,first,path,Fin.prod_univ_succ,first]
    unfold merge shift
    simp only [Pi.add_apply,Pi.single_eq_of_ne (Fin.succ_ne_zero _),add_zero,Pi.single_eq_same]
    rw [phase,phase,phase,inner_add_right,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring
  rw [he]
  ring

theorem merge_expected (hw : 0<w) {t : Fin (h+2) → ℝ} (ht : StrictMono t)
    (k : Fin (h+2) → Space n) :
    expectation w t k = (exp (-(spread w (gap t)*‖k 0‖^2)/(4*w)):ℂ)*
      expectation w (tail t) (merge w t k) := by
  have hp := assemble_law hw (gap_pos ht).le h n
  have hi := path_int hw ht k
  letI := stationary_probability hw n
  letI : IsProbabilityMeasure (innovations w (h+1) n) := by unfold innovations; infer_instance
  rw [expectation,←hp.map_eq,integral_map hp.measurable.aemeasurable
    (by rw [hp.map_eq];exact hi.aestronglyMeasurable),
    integral_prod_symm (fun p => path w t k (assemble w (gap t) p)) (hp.integrable_comp_of_integrable hi)]
  simp_rw [merge_path hw ht]
  rw [integral_const_mul,expectation]

theorem path_gaussian (hw : 0<w) {t : Fin (h+1) → ℝ} (ht : StrictMono t)
    (k : Fin (h+1) → Space n) :
    expectation w t k = (exp (-(Q w t k)/(4*w)):ℂ) := by
  induction h with
  | zero =>
    rw [expectation,q_single,← characteristic hw]
    have he (z : Fin 1 → Space n) : path w t k z=phase (k 0) (z 0) := by simp [path,visits]
    simp_rw [he]
    letI := stationary_probability hw n
    exact (measurePreserving_piUnique (fun _ : Fin 1 => stationary w n)).integral_comp' _
  | succ h ih =>
    rw [merge_expected hw ht,ih (tail_inc ht),q_merge w ht,←Complex.ofReal_mul,←exp_add]
    congr 2
    ring

theorem ordered_characteristic (hw : 0<w) {t : Fin (h+1) → ℝ} (ht : StrictMono t)
    (k : Fin (h+1) → Space n) :
    amplitude w t k=(exp (-energy w n * duration t):ℂ)*expectation w t k := by
  rw [amplitude_exact hw ht,path_gaussian hw ht,←Complex.ofReal_mul,←exp_add,neg_div,sub_eq_add_neg]

end UV.CoherentVisit
