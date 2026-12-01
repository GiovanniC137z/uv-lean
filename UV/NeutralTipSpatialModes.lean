import UV.NeutralTipPairCreation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Projecting a two-position hopping kernel onto independent orthonormal
particle and hole spatial waves gives its fermionic vacuum column. -/
noncomputable section
namespace UV.NeutralTipPair
open MeasureTheory Filter
open scoped ComplexInnerProductSpace ENNReal
variable {X I J K : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
private theorem product_memLp {u v : X→ℂ} (mu : Measurable u) (mv : Measurable v)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    MemLp (fun q : X×X => u q.1*v q.2) 2 (μ.prod μ) := by
  apply (memLp_two_iff_integrable_sq_norm ((mu.comp measurable_fst).mul (mv.comp measurable_snd)).aestronglyMeasurable).2
  simpa only [norm_mul,mul_pow] using ((memLp_two_iff_integrable_sq_norm hu.1).1 hu).mul_prod
    ((memLp_two_iff_integrable_sq_norm hv.1).1 hv)

private theorem mode_inner {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {u v : Y→ℂ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    ⟪hu.toLp u,hv.toLp v⟫ = ∫ x,star (u x)*v x ∂ν := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  rw [hx,hy,RCLike.inner_apply,mul_comm]
  rfl

/-- The coefficient is the unweighted Lebesgue pair overlap for the
chosen one-particle waves and the physical kernel k. Completeness of the
test families is unnecessary for these rows. -/
theorem position_pair_vacuum_column [LinearOrder K]
    (p : I→K) (h : J→K) (ip : Function.Injective p) (ih : Function.Injective h)
    (dis : ∀ i j,p i≠h j) (u : I→X→ℂ) (v : J→X→ℂ)
    (mu : ∀ i,Measurable (u i)) (mv : ∀ j,Measurable (v j))
    (hu : ∀ i,MemLp (u i) 2 μ) (hv : ∀ j,MemLp (v j) 2 μ)
    (ou : Orthonormal ℂ (fun i => (hu i).toLp (u i))) (ov : Orthonormal ℂ (fun j => (hv j).toLp (v j)))
    (k : X×X→ℂ) (hk : MemLp k 2 (μ.prod μ)) :
    let c := fun a : I×J => ∫ q,star (u a.1 q.1*v a.2 q.2)*k q ∂μ.prod μ
    ∃ w : Matter K, Tendsto (fun F => finiteHop p h c F vacuum) atTop (nhds w) ∧
      (∀ a : I×J, ⟪pairState (p a.1) (h a.2),w⟫=c a) ∧ ‖w‖^2=∑' a,‖c a‖^2 := by
  classical
  intro c
  let φ := fun (a : I×J) (q : X×X) => u a.1 q.1*v a.2 q.2
  have mφ (a : I×J) : MemLp (φ a) 2 (μ.prod μ) := product_memLp (mu _) (mv _) (hu _) (hv _)
  have orth : Orthonormal ℂ (fun a => (mφ a).toLp (φ a)) := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [mode_inner]
    have sep (q) : star (φ a q)*φ b q=(star (u a.1 q.1)*u b.1 q.1)*(star (v a.2 q.2)*v b.2 q.2) := by
      dsimp [φ]
      rw [map_mul]
      ring
    simp_rw [sep]
    rw [integral_prod_mul (fun x => star (u a.1 x)*u b.1 x) (fun y => star (v a.2 y)*v b.2 y),←mode_inner (hu _) (hu _),←mode_inner (hv _) (hv _),
      orthonormal_iff_ite.mp ou,orthonormal_iff_ite.mp ov]
    by_cases eu : a.1=b.1 <;> by_cases ev : a.2=b.2 <;> simp [Prod.ext_iff,eu,ev]
  apply one_pair_vacuum_column p h ip ih dis c
  simpa only [mode_inner] using orth.inner_products_summable (x:=hk.toLp k)

end UV.NeutralTipPair
