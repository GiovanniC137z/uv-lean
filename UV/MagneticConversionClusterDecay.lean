import UV.MagneticConversionClusterRapid

/-! Cluster decay across every spatial cut. No restrictions on the intra-component geometry or on the time arguments. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial
variable {I:Type} [LinearOrder I] [Fintype I]
variable {α:Type} {f:I→α→Sample ι→ℂ}

def weight (n:ℕ) (r:ℝ):ℝ:=((1+r)^n)⁻¹

theorem weight_pos (n:ℕ) {r:ℝ} (h:0≤r):0<weight n r:=by
  unfold weight;positivity

theorem weight_le (n:ℕ) {r:ℝ} (h:0≤r):weight n r≤1:=by
  unfold weight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

theorem w_integrable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ:Measure E} [μ.IsAddHaarMeasure]
    {n:ℕ} (h:Module.finrank ℝ E<n):Integrable (fun x:E=>weight n ‖x‖) μ:=by
  apply (integrable_one_add_norm (μ:=μ) (E:=E) (r:=(n:ℝ)) (by exact_mod_cast h)).congr
  filter_upwards with x
  rw [rpow_neg (by positivity),rpow_natCast,weight]

def fieldLinks (F:Field) (t:ι→ℝ) (x:ι→S) (g:I→Sample ι→ℂ):ℂ:=linked (F.cov t x) g

theorem decay (F:Field) (owner:ι→I) (h:∀ i,Tame (f i))
    (r:∀ a,respects owner (fun i=>f i a)) (n:ℕ):
    ∃ K:ℝ,0≤K ∧ ∀ a t x,
      let L:=‖fieldLinks F t x (fun i=>f i a)‖
      L≤K ∧ ∀ p:I→Bool,Mixed p Finset.univ→∀ d:ℝ,0≤d→
        (∀ i j,p (owner i)≠p (owner j)→d≤‖x i-x j‖)→L≤K*weight n d:=by
  obtain ⟨D,u,w⟩:=clustering owner h r
  obtain ⟨C,c,y⟩:=F.rapid (n*2)
  refine ⟨D+D*√C,by positivity,fun a t x=>?_⟩
  obtain ⟨l,k⟩:=w a _ (F.corr t x)
  refine ⟨l.trans (le_add_of_nonneg_right (by positivity)),fun p g d q e=>?_⟩
  have hu:=weight_pos n q
  have m (i j:ι) (a:p (owner i)≠p (owner j)):
      |F.cov t x i j|≤(√C*weight n d)^2:=by
    let z:=massive F.M F.h (t i-t j) (x i-x j)
    have b:(1+d)^(n*2)*|z|≤C:=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (add_le_add_left (e i j a) _) _) (abs_nonneg _)).trans (y _ _)
    rw [weight,mul_pow,Real.sq_sqrt c,inv_pow,←pow_mul,←div_eq_mul_inv,
      le_div_iff₀ (by positivity),mul_comm]
    exact b
  refine (k p g _ (by positivity) m).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left u) hu.le


end Cluster
end UV.Conversion
