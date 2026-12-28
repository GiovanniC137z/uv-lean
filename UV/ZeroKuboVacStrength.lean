import UV.ZeroKuboVacPhysical
import UV.ZeroKuboVacPrice
import UV.ContinueOrderedHopTrace

/-! Absolute matter weight with the actual onsite orientation and sign. All windings and both directions of carrier propagation are retained. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R m g σ : ℝ}
def sign (m σ g : ℝ) (D : Walk n) : ℝ :=
  ∏ j,g * orderedHopOrientedWeight m σ (decide (j.val%2=0)) (D j)
def major (m σ g : ℝ) (D : Walk n) : ℝ :=
  |g|^n * ∏ j, orderedHopDensity m σ (D j)

theorem sign_meas (m σ g : ℝ) (n : ℕ) : Measurable (sign (n:=n) m σ g) :=
  Finset.measurable_prod _ fun j _ => measurable_const.mul
    ((orderedHop_oriented_measurable ..).comp (measurable_pi_apply j))

theorem sign_bound (hs : 0<σ) (m g : ℝ) (D : Walk n) :
    |sign m σ g D| ≤ major m σ g D := by
  rw [sign,major,Finset.abs_prod]
  simp only [abs_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun _ _ => orderedHop_oriented_bound hs _ _ _)) (by positivity)

theorem cost_identity (R m σ g : ℝ) (w : Wind) (d : Walk n) :
    cost m σ g R w d =
      major m σ g (ringWalk R w d) * ((1+(n:ℝ))^2 * size (ringWalk R w d)^4) := by
  simp only [cost,orderedHopWindCost,major,size,ring_length,Fin.prod_univ_castSucc,ring_first,ring_last]
  ring

theorem payment (hs : 0<σ) (R m g : ℝ) (w : Wind) (d : Walk n) :
    |sign m σ g (ringWalk R w d)| * ((1+(n:ℝ))^2*size (ringWalk R w d)^4) ≤
    cost m σ g R w d := by
  rw [cost_identity]
  exact mul_le_mul_of_nonneg_right (sign_bound hs ..) (by positivity)

theorem no_marks (hs : 0<σ) (R m g : ℝ) (w : Wind) (d : Walk n) :
    |sign m σ g (ringWalk R w d)| ≤ cost m σ g R w d := by
  refine le_trans (le_mul_of_one_le_right (abs_nonneg _) ?_) (payment hs R m g w d)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    (one_le_pow₀ (le_add_of_nonneg_right (length_nn _)))

theorem current_cont (B : Background R) (n : ℕ) :
    Continuous (fun p : Step × Walk n => current B p.2 p.1) := by
  apply continuous_finset_sum
  intro i _
  have ho : Continuous (fun z : Step × Walk n => beginStep z.2 i) :=
    (origin_cont _).comp continuous_snd
  have he : Continuous (fun z : Step × Walk n => endStep z.2 i) :=
    (origin_cont _).comp continuous_snd
  have hs := B.cs
  have hf := B.cf
  have ht : Continuous (fun z : Step × Walk n =>
      ∫ t in (0:ℝ)..(1:ℝ),B.field (z.1.1+(endStep z.2 i).1,z.1.2+segment z.2 i t) (z.2 i).2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry,segment,beginStep,endStep]
    have h (j : ℕ) := origin_cont (n:=n) j
    fun_prop
  apply Continuous.add _ ht
  have hp (u : Step × Walk n → ℝ) (hu : Continuous u) :
      Continuous (fun z => ∫ t in (0:ℝ)..u z,B.scalarPart (t,z.1.2+(beginStep z.2 i).2)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ hu
    dsimp [Function.uncurry,beginStep]
    have h (j : ℕ) := origin_cont (n:=n) j
    fun_prop
  have hv (z : Step × Walk n) :=
    primitive_move (z.1.1+(beginStep z.2 i).1) (z.1.1+(endStep z.2 i).1)
      (f:=fun t => B.scalarPart (t,z.1.2+(beginStep z.2 i).2))
      (B.cs.comp (continuous_id.prodMk continuous_const))
  simp only [vertical,hv]
  exact (hp _ (continuous_fst.fst.add he.fst)).sub (hp _ (continuous_fst.fst.add ho.fst))

end UV.SlabPhoton.Vacuum
