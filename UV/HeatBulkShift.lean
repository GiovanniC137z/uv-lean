import UV.HeatBulkEndpoint
import UV.HeatBulkRates

/-! One translate works for the entire expected second difference. Gauge conjugations still act separately on each diagonal element. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}
variable [Fintype I] {P K L U:Table I}
variable [DecidableEq I]


variable {D:Rates} {M:Mesh I}
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {T : ℝ} {W : I → Y → Table I}
theorem best (hp : ν ≠ 0) (hH : Row M (D.s/2) D.H)
    (hs : (∑ i,M.r i^2)=4*ν.real univ)
    (hw : ∀ i, Budget ν M (D.s/2) i T (W i)) :
    ∃ y,(∑ i,limitTable (bundle D M) (bare D M) (W i y) i i)≤4*totalRate D*T := by
  let f (i : I) (y : Y) := limitTable (bundle D M) (bare D M) (W i y) i i
  have h (i : I) : Integrable (f i) ν ∧ (∫ y,f i y ∂ν)≤ totalRate D*T*M.r i^2 :=
    bundle_ledger D M hH (hw i)
  obtain ⟨y,hy⟩ := exists_le_average hp (integrable_finset_sum Finset.univ
    (f:=f) (fun i _ => (h i).1))
  refine ⟨y,hy.trans ?_⟩
  rw [average_eq,smul_eq_mul,integral_finset_sum _ (fun i _ => (h i).1)]
  haveI : NeZero ν := ⟨hp⟩
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => (h i).2))
    (inv_nonneg.mpr measureReal_nonneg)).trans_eq
  rw [←Finset.mul_sum,hs]
  have hn : ν.real univ ≠ 0 := measureReal_univ_ne_zero
  field_simp


def gauge (p:I→ℂ) (B:Family Ω I):ArrayField Ω I:=
  fun x _ s=>twist p (B x s)

theorem select (hp:ν≠0) (hH:Row M (D.s/2) D.H)
    (hs:(∑ i,M.r i^2)=4*ν.real univ)
    (hw:∀ i,Budget ν M (D.s/2) i T (W i)) (hc:0≤c)
    {A B C:Y→Family Ω I}
    (sk:∀ y x s,Skew (A y x s) ∧ Skew (B y x s) ∧ Skew (C y x s))
    (pack:∀ y i,∃ p:I→ℂ,pureGauge p ∧ Packet μ c (dressed D M) (bare D M) (W i y)
      (keep (A y)) (gauge p (B y)) (gauge (-p) (C y))):
    ∃ y,∃ w:Ω→ℝ,Integrable w μ ∧ (∫ x,w x ∂μ)≤c*(256*(4*totalRate D*T)) ∧
        ∀ᵐ x ∂μ, |mixed (trial (A y) (B y) (C y) x)|≤w x:=by
  obtain ⟨y,hy⟩:=best hp hH hs hw
  let N (i:I):=256*limitTable (bundle D M) (bare D M) (W i y) i i
  have z (i:I):Pulse μ c (N i)
      (fun x t s=>gap (A y x s) (B y x s) (C y x s) t.val i i):=by
    obtain ⟨p,h,j⟩:=pack y i
    have q:pureGauge (-p):=fun u=>by rw [Pi.neg_apply,map_neg,h u]
    have k:=j.radial hc i i
    simp only [radialGap,gauge,keep,gap_twist (sk y _ _).2.1 (sk y _ _).2.2 p (-p) h q] at k
    exact k
  obtain ⟨w,a,b,d⟩:=mixed_bound hc (fun x s=>(sk y x s).1)
    (fun x s=>(sk y x s).2.1) (fun x s=>(sk y x s).2.2) z
  refine ⟨y,w,a,b.trans (mul_le_mul_of_nonneg_left ?_ hc),d⟩
  unfold N
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hy (by norm_num)

end Fluctuation
end UV.HeatBulk
