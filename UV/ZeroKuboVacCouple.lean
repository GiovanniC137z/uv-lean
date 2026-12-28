import UV.ZeroKuboVacFast
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Order.LiminfLimsup

/-! A jointly measurable representative of a parameterized L² limit. We select the approximation accuracy separately at each parameter using the measurable limit of finite squared differences. This gives the correct version at each fixed polygon, with no exceptional set of polygons. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
variable {Z X : Type} [MeasurableSpace Z] [MeasurableSpace X]
  {μ : Measure X} [SFinite μ] {f : ℕ → Z × X → ℝ} {F : ℕ → Z → Lp ℝ 2 μ}
  {G : Z → Lp ℝ 2 μ} (hf : ∀ n,Measurable (f n))
  (he : ∀ n z, (F n z : X → ℝ) =ᵐ[μ] fun x => f n (z,x))
  (ht : ∀ z,Tendsto (fun n => F n z) atTop (𝓝 (G z)))

omit [SFinite μ] in
theorem norm_as_square {A B : Lp ℝ 2 μ} {a b : X → ℝ} (ha : (A : X → ℝ) =ᵐ[μ] a)
    (hb : (B : X → ℝ) =ᵐ[μ] b) :
    Integrable (fun x => (a x-b x)^2) μ ∧
      (∫ x,(a x-b x)^2 ∂μ) = ‖A-B‖^2 := by
  have h : (fun x => (a x-b x)^2) =ᵐ[μ] fun x => ‖(A-B) x‖^2 := by
    filter_upwards [Lp.coeFn_sub A B,ha,hb] with x hx hy hz
    rw [hx,Pi.sub_apply,hy,hz,Real.norm_eq_abs,sq_abs]
  refine ⟨((memLp_two_iff_integrable_sq_norm (Lp.memLp (A-B)).aestronglyMeasurable).mp
    (Lp.memLp (A-B))).congr h.symm,?_⟩
  rw [integral_congr_ae h,←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

include hf he ht
theorem error_meas (n : ℕ) : Measurable (fun z => ‖F n z-G z‖^2) := by
  have hh (j : ℕ) : Measurable (fun z => ‖F n z-F j z‖^2) := by
    have hh : Measurable (fun z => ∫ x,(f n (z,x)-f j (z,x))^2 ∂μ) :=
      (((hf n).sub (hf j)).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    have hv (z) := (norm_as_square (he n z) (he j z)).2
    simp_rw [hv] at hh
    exact hh
  exact measurable_of_tendsto_metrizable' atTop hh
    (tendsto_pi_nhds.mpr fun z => ((tendsto_const_nhds.sub (ht z)).norm.pow 2))

theorem joint_rep :
    ∃ J : Z × X → ℝ,Measurable J ∧ ∀ z,(G z : X → ℝ) =ᵐ[μ] fun x => J (z,x) := by
  classical
  have hh (m : ℕ) (z) : ∃ n, ‖F n z-G z‖^2 < (1/2:ℝ)^m := by
    have h : Tendsto (fun n => ‖F n z-G z‖^2) atTop (𝓝 0) := by
      simpa using ((ht z).sub (tendsto_const_nhds (x:=G z))).norm.pow 2
    exact (h.eventually (gt_mem_nhds (by positivity : (0:ℝ)<(1/2:ℝ)^m))).exists
  let rank := fun (m : ℕ) z => Nat.find (hh m z)
  have hm (m) : Measurable (rank m) := measurable_find (hh m)
    (fun k => measurableSet_lt (error_meas hf he ht k) measurable_const)
  let V := fun (m : ℕ) (p : Z × X) => f (rank m p.1) p
  have hv (m) : Measurable (V m) := by
    have hu : Measurable (fun p : ℕ × (Z × X) => f p.1 p.2) :=
      measurable_from_prod_countable_right hf
    exact hu.comp (((hm m).comp measurable_fst).prodMk measurable_id)
  refine ⟨fun p => liminf (fun m => V m p) atTop,Measurable.liminf hv,fun z => ?_⟩
  have hi (m : ℕ) := norm_as_square (he (rank m z) z) (show (G z : X → ℝ) =ᵐ[μ] (G z : X → ℝ) from EventuallyEq.rfl)
  have h : ∀ᵐ x ∂μ,Tendsto (fun m => V m (z,x)) atTop (𝓝 (G z x)) :=
    close_sq (f:=fun m x => V m (z,x)) (g:=(G z : X → ℝ)) (fun m => (hi m).1)
      (fun m => (hi m).2.le.trans (Nat.find_spec (hh m z)).le)
  exact h.mono fun _ hx => hx.liminf_eq.symm

end UV.SlabPhoton.Vacuum
