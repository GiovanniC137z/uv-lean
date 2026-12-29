import UV.MagneticConversionClusterTame
import UV.MagneticConversionClusterMeasurable

/-! Normal averaging and a quantitative estimate for changing the covariance. Constants are independent of the external parameter. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {α:Type} {f g:α→Sample ι→ℂ}

def avg (A:Cov ι) (F:Sample ι→ℂ):ℂ:=∫ z,F (draw A z) ∂noise ι

theorem avg_law (A:Cov ι) {F:Sample ι→ℂ} (h:Measurable F):
    avg A F=∫ x,F x ∂law A:=
  (integral_map (draw_cont A).measurable.aemeasurable h.aestronglyMeasurable).symm

theorem measurable_avg [MeasurableSpace α] {A:α→Cov ι}
    (a:∀ x,Corr (A x)) (h:∀ i j,Measurable (fun x=>A x i j))
    (m:Measurable (fun w:α × Sample ι=>f w.1 w.2)):
    Measurable (fun x=>avg (A x) (f x)):=by
  have u:Measurable (fun w:α × Sample ι=>draw (A w.1) w.2):=
    measurable_draw (A:=fun w:α × Sample ι=>A w.1)
      (fun _=>a _) (fun i j=>(h i j).comp measurable_fst) measurable_snd
  have v:Measurable (fun w:α × Sample ι=>f w.1 (draw (A w.1) w.2)):=
    m.comp (measurable_fst.prodMk u)
  exact v.stronglyMeasurable.integral_prod_right'.measurable

theorem Tame.average (q:Tame f):
    ∃ K:ℝ,0≤K ∧ ∀ a A,Corr A→Integrable (fun z=>f a (draw A z)) (noise ι) ∧
      ‖avg A (f a)‖≤K ∧ ∀ B,Corr B→∀ ε:ℝ,0≤ε→
      (∀ i j,|A i j-B i j|≤ε^2)→‖avg A (f a)-avg B (f a)‖≤K*ε:=by
  obtain ⟨m,C,k,p,e⟩:=q
  let n:ℝ:=Fintype.card ι
  let D:=n*(1+n)
  have r:0≤n:=by unfold n;positivity
  have d:n≤D:=by unfold D;nlinarith
  have l:=r.trans d
  let W:=fun z:Sample ι=>C*(1+D*‖z‖)^(k+1)
  have w:Integrable W (noise ι):=(noise_norm _ _ _).const_mul _
  have x (A:Cov ι) (g:Corr A) (z:Sample ι):‖draw A z‖≤D*‖z‖:=
    (g.draw_norm z).trans (mul_le_mul_of_nonneg_right d (norm_nonneg _))
  have b (a:α) (A:Cov ι) (g:Corr A) (z:Sample ι):‖f a (draw A z)‖≤W z:=by
    refine (e a _ (by positivity) _ (x A g z)).1.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp;positivity) (by omega)) p
  have t (a:α) (A:Cov ι) (g:Corr A):Integrable (fun z=>f a (draw A z)) (noise ι):=
    w.mono' ((m a).comp (draw_cont A).measurable).aestronglyMeasurable
      (Eventually.of_forall (b a A g))
  refine ⟨∫ z,W z ∂noise ι,integral_nonneg (fun z=>by unfold W;positivity),fun a A g=>
    ⟨t a A g,norm_integral_le_of_norm_le w (Eventually.of_forall (b a A g)),?_⟩⟩
  intro B u ε h y
  unfold avg
  rw [←integral_sub (t a A g) (t a B u),←integral_mul_const]
  apply norm_integral_le_of_norm_le (w.mul_const ε)
  filter_upwards with z
  have j:=draw_diff g u h y z
  have o:= (e a _ (by positivity) _ (x A g z)).2 _ (x B u z)
  refine o.trans ((mul_le_mul_of_nonneg_left j (by positivity)).trans ?_)
  unfold W
  rw [pow_succ,←mul_assoc C ((1+D*‖z‖)^k) (1+D*‖z‖),mul_assoc _ (1+D*‖z‖) ε]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by change D*‖z‖≤1+D*‖z‖;linarith) h) (by positivity)


end Cluster
end UV.Conversion
