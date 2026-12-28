import UV.ZeroBlockBudget

/-! A fixed change of spin structure has a uniform cost in the
massive denominator. The ordinary Hilbert–Schmidt exponent stays
at four even when the widths tend to zero. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

def ratio (m : ℝ) (a : V) := 2 + 2*‖a‖^2/m^2

variable {m : ℝ}

theorem ratio_nonneg (m : ℝ) (a : V) : 0 ≤ ratio m a := by
  unfold ratio
  positivity

theorem shifted_weight (hm : 0 < m) (q a : V) :
    (‖q+a‖^2+m^2)⁻¹ ≤ ratio m a * (‖q‖^2+m^2)⁻¹ := by
  have h := norm_sub_le (q+a) a
  rw [add_sub_cancel_right] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  have he : ‖q‖^2+m^2 ≤ 2*(‖q+a‖^2+m^2) + 2*‖a‖^2 := by
    nlinarith [sq_nonneg (‖q+a‖ - ‖a‖),sq_nonneg m]
  rw [←div_eq_mul_inv,inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,ratio,add_mul]
  refine he.trans (add_le_add le_rfl ?_)
  exact (div_mul_cancel₀ (2*‖a‖^2) (sq_pos_of_pos hm).ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))

theorem shifted_budget (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ (h : σ ∈ Set.Ioc (0:ℝ) 1) (e : ℝ)
      {A : V → V} (ha : Continuous A), Budget (divided D h a e ha m) (C/σ^4) := by
  obtain ⟨C,hC,h⟩ := periodic_budget D hm
  refine ⟨ratio m a*C,mul_nonneg (ratio_nonneg m a) hC,?_⟩
  intro σ hs e A ha
  let U := fun l k => block D hs a e ha l k * freeDiracPropagator m (D.mom k)
  let Y := divided D hs a e ha m
  have hu : Budget U (C/σ^4) := h σ hs a e ha
  have s := hu.1.mul_left (ratio m a)
  have hb (p) : energy Y p ≤ ratio m a * energy U p := by
    simp only [energy,Y,U,divided,relative_chord_spin_block_at hm]
    rw [mul_left_comm (ratio m a)]
    exact mul_le_mul_of_nonneg_left (shifted_weight hm _ a) (spin_nonneg _)
  have sy := s.of_nonneg_of_le (energy_nn Y) hb
  refine ⟨sy,(sy.tsum_le_tsum hb s).trans ?_⟩
  rw [tsum_mul_left,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hu.2 (ratio_nonneg m a)

open private spinIndex from UV.RelativeChordDeterminantLimit

def flatten (Y : TorusMode → TorusMode → DiracMatrix) (l k : RelativeSpinMode) :=
  Y l.2 k.2 l.1 k.1

theorem flatten_budget {Y : TorusMode → TorusMode → DiracMatrix} {C : ℝ} (hy : Budget Y C) :
    let f := fun p : RelativeSpinMode × RelativeSpinMode => ‖flatten Y p.1 p.2‖^2
    Summable f ∧ ∑' p, f p ≤ C := by
  intro f
  let u := f ∘ spinIndex
  have collapse q : (∑' ij : Fin 4 × Fin 4, u (q,ij)) = energy Y q := by
    rw [tsum_fintype,Fintype.sum_prod_type]
    simp only [energy,chargeInclusiveSquare,←Complex.sq_norm]
    rfl
  have su : Summable u := (summable_prod_of_nonneg (f := u) (fun _ => sq_nonneg _)).mpr
    ⟨fun _ => summable_of_finite_support (Set.toFinite _), by simpa only [collapse] using hy.1⟩
  refine ⟨spinIndex.summable_iff.mp su,?_⟩
  calc
    (∑' p,f p) = ∑' p,u p := (spinIndex.tsum_eq f).symm
    _ = ∑' q,energy Y q := by rw [su.tsum_prod]; simp only [collapse]
    _ ≤ C := hy.2

end UV.RelativeSpectrum.Twist