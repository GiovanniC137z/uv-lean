import UV.MagneticRateBands

/-! Normal traces of the magnetic series. The summability estimate is
on the Cartesian product of insertion orders and normal eigenvectors.
It justifies exchanging the two sums, including at nonzero field. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable {t b : ℝ} (m : Medium)

theorem moment_abs (ht : 0<t) (b : ℝ) :
    Summable (fun n => |momentLoss b m.M t n| * m.D^n) := by
  have hm := m.pos
  have h : |m.D|<m.M := (abs_of_pos hm).trans_lt m.decay
  have hs := (moment_sum (horizontal 0) ht h).summable.add
    (moment_sum (horizontal b) ht h).summable
  apply hs.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hm.le _))
  intro n
  dsimp only
  rw [mul_comm,←mul_add,momentLoss]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hm.le _)
  simpa only [abs_of_nonneg (moment_nn (horizontal 0) m.M ht n),
    abs_of_nonneg (moment_nn (horizontal b) m.M ht n)] using
    abs_sub (moment (horizontal 0) m.M t n) (moment (horizontal b) m.M t n)

theorem entry_series {P : ℕ → NOp} {A : NOp} (h : HasSum P A) (i : ModeIndex) :
    HasSum (fun n => entry (P n) i) (entry A i) := by
  exact ((ContinuousLinearMap.apply ℂ ModeSpace (modes i)).hasSum h).mapL
    (innerSL ℂ (modes i))

theorem trace_series {P : ℕ → NOp} {A : NOp} {B : ℕ → ℝ}
    (h : HasSum P A) (hs : Summable B) (hb : ∀ n,dominates (P n) (B n)) :
    Summable (fun i => ‖entry A i‖) ∧ HasSum (fun n => tr (P n)) (tr A) := by
  let f (n : ℕ) (i : ModeIndex) := entry (P n) i
  let d := fun p : ℕ × ModeIndex => ‖f p.1 p.2‖
  have hrow (n : ℕ) : Summable (fun i => d (n,i)) := (hb n).1
  have hsums : Summable (fun n => ∑' i,d (n,i)) :=
    hs.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun n => (hb n).2
  have hd : Summable d :=
    (summable_prod_of_nonneg (f:=d) (fun _ => norm_nonneg _)).2 ⟨hrow,hsums⟩
  have he (i) : (∑' n,f n i)=entry A i := (entry_series h i).tsum_eq
  have hc : Summable (fun i => ∑' n,d (n,i)) := hd.prod_symm.prod
  constructor
  · apply hc.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [←he i]
    exact norm_tsum_le_tsum_norm (hd.prod_symm.prod_factor i)
  have hh : Summable (Function.uncurry f) := hd.of_norm
  have ht : HasSum (fun n => tr (P n)) (∑' n,∑' i,f n i) := hh.prod.hasSum
  rw [←hh.tsum_comm] at ht
  simp_rw [he] at ht
  exact ht

theorem horizontal_trace (ht : 0<t) (b : ℝ) :
    Summable (fun i => ‖entry (lossOp m b t) i‖) ∧
      HasSum (fun n => momentLoss b m.M t n • tr (ordered m.W n t)) (tr (lossOp m b t)) := by
  obtain ⟨B,_,hb⟩ := trace_est m ht
  let a := momentLoss b m.M t
  have hd (n : ℕ) : dominates (a n • ordered m.W n t) (B/t*(|a n| * m.D^n)) := by
    have ⟨h,hb'⟩ := hb t ht le_rfl n
    unfold dominates
    simp only [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [tsum_mul_left]
    exact ⟨h.mul_left _,(mul_le_mul_of_nonneg_left hb' (abs_nonneg (a n))).trans_eq (by ring)⟩
  have hr := trace_series (loss_sum_op m ht b) ((moment_abs m ht b).mul_left (B/t)) hd
  refine ⟨hr.1,hr.2.congr_fun ?_⟩
  intro n
  unfold tr
  rw [←tsum_const_smul'']
  apply tsum_congr
  intro i
  rw [entry,entry,ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
    Complex.real_smul]

def traceWord (m : Medium) (k : ℕ) (t : ℝ) :=
  word m.M (fun n => tr (ordered m.W n t)) k

def traceCoefficient (m : Medium) (k : ℕ) (t : ℝ) :=
  (analyticLoss.coeff k*t^k) • traceWord m k t

theorem horizontal_series (ht : 0<t) (h : |b*(t*(m.M+m.D))|<analyticLoss.radius) :
    HasSum (fun k => b^(k+2) • traceCoefficient m k t) (tr (lossOp m b t)) := by
  obtain ⟨B,_,hb⟩ := trace_est m ht
  rw [←(horizontal_trace m ht b).2.tsum_eq]
  exact analyticLoss.lift (A:=fun n => tr (ordered m.W n t)) (C:=B/t)
    ht m.pos m.decay (fun n => (hb t ht le_rfl n).trace_le) h

theorem traceWord_zero (ht : 0<t) : traceWord m 0 t=(mult t:ℂ) := by
  simp [traceWord,word,shiftTerm,ordered,trace_zero ht]

theorem traceWord_bound {B : ℝ}
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (k : ℕ) :
    ‖traceWord m k t‖ ≤ B/t*(m.M+m.D)^k := by
  rw [traceWord,word,←shift_mass m.center.le m.pos.le,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun n _ => ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (h n).trace_le (abs_nonneg _)).trans_eq (by ring)

end UV.HorizontalField
