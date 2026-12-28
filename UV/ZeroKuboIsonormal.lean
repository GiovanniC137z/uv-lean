import UV.ZeroKuboCylinder
import Mathlib.MeasureTheory.Function.L2Space

/-! The full isonormal linear probe. Square summability of the free covariance coefficients suffices for convergence in mean square. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Type} {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (white I))
  (u : I → ℝ)
open scoped RealInnerProductSpace

def summand (i : I) : Lp ℝ 2 μ :=
  ((slot_lp hx i).const_mul (u i)).toLp (fun x => u i*X x i)

def isonormal : Lp ℝ 2 μ := ∑' i,summand hx u i

omit [IsProbabilityMeasure μ] in
theorem partial_ae (s : Finset I) :
    (⇑(∑ i∈s,summand hx u i)) =ᵐ[μ] fun x => cylinder s u (X x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [cylinder] using (Lp.coeFn_zero ℝ 2 μ)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he : (summand hx u i : Ω → ℝ) =ᵐ[μ] fun x => u i*X x i :=
      MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_add (summand hx u i) (∑ j∈s,summand hx u j),he,ih] with x h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃,cylinder,cylinder,Finset.sum_insert hi]

theorem partial_sq (s : Finset I) : ‖∑ i∈s,summand hx u i‖^2=cost s u := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,←energy_cylinder hx]
  apply integral_congr_ae
  filter_upwards [partial_ae hx u s] with x h
  rw [h,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem summand_summable (hu : Summable (fun i => u i^2)) : Summable (summand hx u) := by
  rw [summable_iff_vanishing_norm]
  intro ε he
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hu (ε^2) (by positivity)
  refine ⟨s,fun t ht => ?_⟩
  have hh := (le_abs_self _).trans_lt (hs t ht)
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((partial_sq hx u t).trans_lt hh)

theorem isonormal_sq (hu : Summable (fun i => u i^2)) :
    ‖isonormal hx u‖^2 = ∑' i,u i^2 :=
  tendsto_nhds_unique (((summand_summable hx u hu).hasSum.norm.pow 2).congr
    (partial_sq hx u)) hu.hasSum

end UV.SlabPhoton
