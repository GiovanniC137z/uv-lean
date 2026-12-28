import UV.ZeroKuboVacAction

/-! The characteristic functional is taken on the very same jointly measurable line values used in the full logarithm. A finite product of phases admits one scalar factor with all diagonal and off-diagonal contributions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {I : Type} [Fintype I] (b : I → ℝ) (P : I → Packet)
    {R a : ℝ} (hr : 0<R) (ha : 0<a)

omit [Fintype I] in
theorem weighted_ae (B : I → Lp ℝ 2 (white Key)) (f : I → Sample → ℝ)
    (h : ∀ i,(B i : Sample → ℝ) =ᵐ[white Key] f i) (s : Finset I) :
    (⇑(∑ l∈s,b l • B l)) =ᵐ[white Key] fun x => ∑ l∈s,b l * f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℝ 2 (white Key))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (b i • B i) (∑ l∈s,b l • B l),Lp.coeFn_smul (b i) (B i),
      h i,ih] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄,Finset.sum_insert hi]

theorem finite_sum_current (a : ℝ) (n : ℕ) :
    (∑ i∈trunc n,summand canonical (collective hr a b P) i) =
      ∑ l,b l • finiteCurrent hr a n (P l).2 := by
  apply Lp.ext
  apply (partial_ae canonical _ _).trans
  refine EventuallyEq.trans ?_ (weighted_ae b _ (fun l x => truncated hr a n ((P l).2,x))
    (fun l => finite_ae hr a n (P l).2) Finset.univ).symm
  apply ae_of_all
  intro x
  simp only [cylinder,truncated,collective,id_eq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

include ha
theorem assemble_current :
    isonormal canonical (collective hr a b P) = ∑ l,b l • fullCurrent hr a (P l).2 := by
  have h := (summand_summable canonical _ (collective_sum b P hr ha)).hasSum.comp trunc_limit
  have hu : Tendsto (fun n => ∑ l,b l • finiteCurrent hr a n (P l).2) atTop
      (𝓝 (∑ l,b l • fullCurrent hr a (P l).2)) :=
    tendsto_finset_sum _ fun l _ => (current_limit hr ha (P l).2).const_smul (b l)
  exact tendsto_nhds_unique h (hu.congr (fun n => (finite_sum_current b P hr a n).symm))

theorem integrated_phases (q : ℝ) :
    (∫ x,∏ l,character (q*b l*actual hr ha (P l).1 ((P l).2,x)) ∂white Key) =
      (exp (-(q^2*gaussAction R a b P)/2):ℂ) *
        (∫ x,character (q*isonormal canonical (spatial (collective hr a b P)) x) ∂white Key) := by
  apply Eq.trans _ (factor b P hr ha q)
  rw [assemble_current b P hr ha]
  apply integral_congr_ae
  filter_upwards [weighted_ae b _ (fun l x => actual hr ha (P l).1 ((P l).2,x))
    (fun l => exact_ae hr ha (P l).2) Finset.univ] with x hx
  rw [hx]
  unfold character
  rw [←Complex.exp_sum,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun _ _ => by rw [mul_assoc])

end UV.SlabPhoton.Vacuum
