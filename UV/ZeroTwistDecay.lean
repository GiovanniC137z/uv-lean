import UV.ZeroHalfStep

/-! Four dimensions only require a square-summable remainder.
All dependence on the carrier period in this estimate is explicit. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

def shiftCost (m : ℝ) (a : V) : ℝ := 1+(1+‖a‖)/m

theorem mass_decay {m : ℝ} (hm : 0 < m) (q a : V) :
    ‖freeDiracPropagator m (q+a)‖ ≤ shiftCost m a / (1+‖q‖) := by
  let z := ‖q+a‖^2+m^2
  have hz : 0 < z := by unfold z; positivity
  have h₁ : ‖q+a‖ ≤ Real.sqrt z := by
    rw [Real.le_sqrt (norm_nonneg _) hz.le]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h₂ : m ≤ Real.sqrt z := by
    rw [Real.le_sqrt hm.le hz.le]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h := norm_sub_le (q+a) a
  rw [add_sub_cancel_right] at h
  rw [wilson_free_propagator_norm hm,inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hz) (by positivity)).mpr
  rw [shiftCost,one_mul,add_mul,one_mul]
  have ht := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (1+‖a‖)/m)
  rw [div_mul_cancel₀ _ hm.ne'] at ht
  change 1 + ‖q‖ ≤ Real.sqrt z + (1+‖a‖)/m * Real.sqrt z
  linarith

def remainderCost (m : ℝ) (a : V) :=
  shiftCost m 0 * ‖shiftSymbol a‖ * shiftCost m (a+a) * ‖shiftSymbol a‖ * shiftCost m a

theorem tail_decay {m : ℝ} (hm : 0 < m) (q a : V) :
    ‖tail m q a‖ ≤ remainderCost m a / (1+‖q‖)^3 := by
  have h₀ := mass_decay hm q 0
  rw [add_zero] at h₀
  have h₂ := mass_decay hm q (a+a)
  rw [←add_assoc] at h₂
  have h₁ := mass_decay hm q a
  have cmul {X Y : DiracMatrix} {x y : ℝ} (hx : ‖X‖ ≤ x) (hy : ‖Y‖ ≤ y) :
      ‖X*Y‖ ≤ x*y :=
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  refine (cmul (cmul (cmul (cmul h₀ (le_refl ‖shiftSymbol a‖)) h₂)
    (le_refl ‖shiftSymbol a‖)) h₁).trans_eq ?_
  unfold remainderCost
  simp only [div_eq_mul_inv,←inv_pow]
  ring

theorem tail_summable {m : ℝ} (hm : 0 < m) :
    Summable (fun k => ‖tail m (D.mom k) a‖^2) := by
  refine ((Chord.packet_sum D).mul_left (remainderCost m a ^ 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun k => ?_)
  refine (pow_le_pow_left₀ (norm_nonneg _) (tail_decay hm (D.mom k) a) 2).trans_eq ?_
  unfold normalPacketWeight
  rw [div_pow,←pow_mul,div_eq_mul_inv]
  rfl

end UV.RelativeSpectrum.Twist