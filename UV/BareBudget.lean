import UV.BareWick

/-! The inhomogeneous contact is bounded by a single variance at the same point. This gives true integrability on every finite volume with bounded probe and bounded on-site variance. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.BareContact
open Polynomial


variable {E Ω X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {ν : Measure X}
  {N : ℕ}

def coeffAt (N : ℕ) (f y : E) := ((atField f y)^N).coeff (2*N-2)

theorem budget (hn : 2≤N) (f y : E) :
    (N:ℝ)*‖f‖^(2*N-2)*‖y‖^2 ≤ coeffAt N f y ∧
    coeffAt N f y ≤ ((N:ℝ)+2*N*(N-1:ℝ))*‖f‖^(2*N-2)*‖y‖^2 := by
  have h : 0 ≤ (N-1:ℝ) := by
    have : (2:ℝ)≤N := by exact_mod_cast hn
    linarith
  rw [coeffAt,external hn]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (directional f y)
    (by positivity : 0≤2*(N:ℝ)*(N-1:ℝ)*‖f‖^(2*N-4))) _).trans_eq ?_
  rw [show 2*N-2=2*N-4+2 by omega,pow_add]
  ring

theorem integrable_contact [SFinite μ] [IsFiniteMeasure ν] (hn : 2≤N)
    {f : X → E} {G : X → Ω → E} {M V : ℝ}
    (hf : AEStronglyMeasurable f ν) (hM : ∀ᵐ x ∂ν, ‖f x‖≤M)
    (hm : AEStronglyMeasurable (Function.uncurry G) (ν.prod μ))
    (hi : ∀ᵐ x ∂ν,Integrable (fun y => ‖G x y‖^2) μ)
    (hb : ∀ᵐ x ∂ν,(∫ y,‖G x y‖^2 ∂μ)≤V) :
    Integrable (fun x => ∫ y,coeffAt N (f x) (G x y) ∂μ) ν := by
  let B := (N:ℝ)+2*N*(N-1:ℝ)
  have hc : Continuous (fun z : E×E => coeffAt N z.1 z.2) := by
    unfold coeffAt
    simp_rw [external hn]
    fun_prop
  have h := hc.comp_aestronglyMeasurable
    ((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk hm)
  have hh : 0 ≤ (N-1:ℝ) := by
    have : (2:ℝ)≤N := by exact_mod_cast hn
    linarith
  have hp : 0≤B := by unfold B;positivity
  refine (integrable_const (B*M^(2*N-2)*V)).mono' h.integral_prod_right' ?_
  filter_upwards [hM,hi,hb] with x hx hi' hv
  have he (y) : 0≤coeffAt N (f x) (G x y) :=
    le_trans (by positivity) (budget hn _ _).1
  rw [Real.norm_of_nonneg (integral_nonneg he)]
  refine (integral_mono_of_nonneg (Eventually.of_forall he)
    (hi'.const_mul (B*‖f x‖^(2*N-2))) (Eventually.of_forall fun y => (budget hn _ _).2)).trans ?_
  rw [integral_const_mul]
  have hnn := integral_nonneg (μ:=μ) (fun y => sq_nonneg ‖G x y‖)
  have hm' := (norm_nonneg _).trans hx
  gcongr

end UV.BareContact
