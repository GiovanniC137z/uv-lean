import UV.ContinueOrderedCurrentMatterWeights
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Differentiation of the absolutely summable continuum matter logarithm.
The displacement integrals and the infinite hopping sum are differentiated
using integrable and summable bounds uniform over all real backgrounds. -/

noncomputable section

open MeasureTheory Filter Metric
open scoped Topology ContinuousMap

namespace UV.SectorPlane.OrderedTwoBandPath

structure MatterSeries where
  m : ℝ
  σ : ℝ
  g : ℝ
  hσ : 0 < σ
  gap : 2*|g| < m
  φ : (n : ℕ) → OrderedHopPhases n
  measurable : ∀ n j s, Measurable (φ n j s)

def MatterSeries.word (S : MatterSeries) (n : ℕ) (d : Fin n → OrderedHopStep) : ℂ :=
  orderedHopLogWord S.m S.σ S.g (S.φ n) d

def MatterSeries.term (S : MatterSeries) (W : MatterWeight) (q : ℝ) (B : RealConnection)
    (n : ℕ) (d : Fin n → OrderedHopStep) : ℂ :=
  W.value n d*S.word n d*(returnPath d).connectionPhase q B

def MatterSeries.total (S : MatterSeries) (W : MatterWeight) (q : ℝ) (B : RealConnection) : ℂ :=
  ∑' n, ∫ d, S.term W q B n d

private def MatterSeries.budget (S : MatterSeries) (W : MatterWeight) (n : ℕ) (d : Fin n → OrderedHopStep) : ℝ :=
  W.C*((orderedVertexCost d)^W.degree*‖S.word n d‖)

private theorem MatterSeries.budget_control (S : MatterSeries) (W : MatterWeight) :
    (∀ n, Integrable (S.budget W n)) ∧ Summable (fun n => ∫ d, S.budget W n d) := by
  have h := orderedVertexCost_log_summable S.hσ S.gap W.degree S.φ S.measurable
  exact ⟨fun n => (h.1 n).const_mul W.C,by simpa only [budget,word,integral_const_mul] using h.2.mul_left W.C⟩

private theorem MatterSeries.term_bound (S : MatterSeries) (W : MatterWeight) (q : ℝ) (B : RealConnection)
    (n : ℕ) (d : Fin n → OrderedHopStep) : ‖S.term W q B n d‖ ≤ S.budget W n d := by
  simp only [term,norm_mul,norm_connection_phase,mul_one,budget,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (W.bound n d) (norm_nonneg _)

theorem MatterSeries.term_integrable (S : MatterSeries) (W : MatterWeight) (q : ℝ) (B : RealConnection)
    (n : ℕ) : Integrable (S.term W q B n) := by
  apply ((S.budget_control W).1 n).mono'
  · exact (((W.measurable n).mul (orderedHop_log_word_measurable S.m S.σ S.g (S.measurable n))).mul
      (continuous_return_phase q B).measurable).aestronglyMeasurable
  · exact ae_of_all _ (S.term_bound W q B n)

theorem MatterSeries.term_summable (S : MatterSeries) (W : MatterWeight) (q : ℝ) (B : RealConnection) :
    Summable (fun n => ∫ d, ‖S.term W q B n d‖) :=
  Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun n => integral_mono (S.term_integrable W q B n).norm ((S.budget_control W).1 n) (S.term_bound W q B n))
    (S.budget_control W).2

theorem MatterSeries.sum_integrable (S : MatterSeries) (W : MatterWeight) (q : ℝ) (B : RealConnection) :
    Summable (fun n => ∫ d, S.term W q B n d) :=
  Summable.of_norm_bounded (S.term_summable W q B) (fun _ => norm_integral_le_integral_norm _)

theorem connection_phase_derivative_at (P : OrderedTwoBandPath) (q : ℝ) (B A : RealConnection) (r : ℝ) :
    HasDerivAt (fun x : ℝ => P.connectionPhase q (B+x • A))
      ((-Complex.I*(q:ℂ)*(P.connectionIntegral A:ℂ))*P.connectionPhase q (B+r • A)) r := by
  let k := -Complex.I*(q:ℂ)*(P.connectionIntegral A:ℂ)
  let c := -Complex.I*(q:ℂ)*(P.connectionIntegral B:ℂ)
  have he (x : ℝ) : P.connectionPhase q (B+x • A) = Complex.exp (c+(x:ℂ)*k) := by
    rw [connectionPhase,P.connection_integral_variation]
    push_cast
    congr 1
    dsimp [c,k]
    ring
  simp_rw [he]
  simpa only [id_eq,k,one_mul,mul_comm] using
    ((((hasDerivAt_id (r:ℂ)).mul_const k).const_add c).cexp).comp_ofReal

theorem MatterSeries.direction (S : MatterSeries) (W : MatterWeight) (q : ℝ) (B A : RealConnection)
    (hA : ∀ n (d : Fin n → OrderedHopStep), |(returnPath d).connectionIntegral A| ≤ orderedVertexCost d) :
    HasDerivAt (fun r : ℝ => S.total W q (B+r • A))
      (S.total (W.mul (realProbeWeight q A hA)) q B) 0 := by
  let V := W.mul (realProbeWeight q A hA)
  let F := fun (n : ℕ) (r : ℝ) => ∫ d, S.term W q (B+r • A) n d
  let D := fun (n : ℕ) (r : ℝ) => ∫ d, S.term V q (B+r • A) n d
  have hd (n : ℕ) (r : ℝ) : HasDerivAt (F n) (D n r) r := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x d => S.term W q (B+x • A) n d)
      (F' := fun x d => S.term V q (B+x • A) n d) (x₀ := r) (bound := S.budget V n) (show (0:ℝ)<1 by norm_num)
      (.of_forall fun x => (S.term_integrable W q (B+x • A) n).aestronglyMeasurable)
      (S.term_integrable W q _ n) (S.term_integrable V q _ n).aestronglyMeasurable
      (ae_of_all _ fun d x _ => S.term_bound V q _ n d) ((S.budget_control V).1 n) ?_).2
    refine ae_of_all _ fun d x _ => ?_
    convert ((returnPath d).connection_phase_derivative_at q B A x).const_mul (W.value n d*S.word n d) using 1
    dsimp [term,V,MatterWeight.mul,realProbeWeight]
    ring
  have hb (n : ℕ) (x : ℝ) : ‖D n x‖ ≤ ∫ d, S.budget V n d :=
    (norm_integral_le_integral_norm _).trans (integral_mono (S.term_integrable V q _ n).norm ((S.budget_control V).1 n)
      (S.term_bound V q (B+x • A) n))
  have hz : Summable (fun n => F n 0) := S.sum_integrable W q (B+(0:ℝ) • A)
  have h := hasDerivAt_tsum (S.budget_control V).2 hd hb hz 0
  have hzero : B+(0:ℝ) • A = B := by
    apply Prod.ext
    · ext x
      change B.1 x+0*A.1 x = B.1 x
      ring
    · ext x v
      change B.2 x v+0*A.2 x v = B.2 x v
      ring
  simpa only [F,D,hzero,total,V] using h

theorem MatterSeries.total_add (S : MatterSeries) (V W : MatterWeight) (q : ℝ) (B : RealConnection) :
    S.total (V.add W) q B = S.total V q B + S.total W q B := by
  unfold total
  rw [←(S.sum_integrable V q B).tsum_add (S.sum_integrable W q B)]
  apply tsum_congr
  intro n
  rw [←integral_add (S.term_integrable V q B n) (S.term_integrable W q B n)]
  simp only [term,MatterWeight.add,add_mul]

theorem MatterSeries.total_const_mul (S : MatterSeries) (c : ℂ) (W : MatterWeight) (q : ℝ) (B : RealConnection) :
    S.total ((MatterWeight.const c).mul W) q B = c*S.total W q B := by
  simp only [total,term,MatterWeight.mul,MatterWeight.const,mul_assoc,integral_const_mul,tsum_mul_left]

end UV.SectorPlane.OrderedTwoBandPath
