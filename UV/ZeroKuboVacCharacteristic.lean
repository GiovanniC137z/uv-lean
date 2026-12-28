import UV.ZeroKuboIsonormal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Characteristic function of a real white-noise probe. The scalar Gaussian contributes its full quadratic form even for signed sums of inserts on overlapping time intervals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


open ProbabilityTheory
variable {I : Type}
def character (u : ℝ) := Complex.exp ((u:ℂ)*Complex.I)
theorem character_cont : Continuous character := by unfold character;fun_prop

theorem white_slot (t : ℝ) : (∫ x,character (t*x) ∂gaussianReal 0 1) =
    Complex.exp (-((t:ℂ)^2)/2) := by
  simp only [character,Complex.ofReal_mul,←charFun_apply_real]
  rw [charFun_gaussianReal]
  congr 1
  simp [neg_div]

theorem white_vector [Fintype I] (u : I → ℝ) (q : ℝ) :
    (∫ x,character (q*pairing u x) ∂iid I) =
      Complex.exp ((-(q^2*power u)/2:ℝ):ℂ) := by
  have he (x : I → ℝ) : character (q*pairing u x)=∏ i, character (q*u i*x i) := by
    unfold character pairing
    rw [←Complex.exp_sum,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]
    exact congrArg Complex.exp (Finset.sum_congr rfl fun _ _ => by rw [mul_assoc])
  simp_rw [he]
  rw [iid,integral_fintype_prod_eq_prod (fun i y => character (q*u i*y))]
  simp_rw [white_slot]
  rw [←Complex.exp_sum]
  congr 1
  simp only [power,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_sum,Complex.ofReal_pow,mul_pow]
  rw [←Finset.sum_div,Finset.sum_neg_distrib,←Finset.mul_sum]

theorem white_cylinder (s : Finset I) (u : I → ℝ) (q : ℝ) :
    (∫ x,character (q*cylinder s u x) ∂white I) =
      Complex.exp ((-(q^2*SlabPhoton.cost s u)/2:ℝ):ℂ) := by
  have hm : Measurable (fun x => character (q*pairing (s.restrict u) x)) := by
    apply character_cont.measurable.comp
    unfold pairing
    fun_prop
  have h := white_vector (s.restrict u) q
  rw [power_restrict,←(restriction s).map_eq,integral_map (restriction s).measurable.aemeasurable
    hm.aestronglyMeasurable] at h
  simpa only [cylinder_restrict] using h

theorem white_character [Countable I] (u : I → ℝ) (hu : Summable fun i => u i ^2) (q : ℝ) :
    (∫ x,character (q*isonormal (MeasurePreserving.id (white I)) u x) ∂white I) =
      Complex.exp ((-(q^2*(∑' i,u i^2))/2:ℝ):ℂ) := by
  let hx := MeasurePreserving.id (white I)
  let G := fun s : Finset I => ∑ i∈s,summand hx u i
  have ht : Tendsto G atTop (𝓝 (isonormal hx u)) := (summand_summable hx u hu).hasSum
  obtain ⟨s,hs,h⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  have ha : Tendsto (fun n => ∫ x,character (q*G (s n) x) ∂white I)
      atTop (𝓝 (∫ x,character (q*isonormal hx u x) ∂white I)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (character_cont.measurable.comp (measurable_const.mul
        (Lp.stronglyMeasurable (G (s n))).measurable)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
    exact h.mono fun _ hx' => (character_cont.tendsto _).comp (hx'.const_mul q)
  have he (n) : (∫ x,character (q*G (s n) x) ∂white I)=
      Complex.exp ((-(q^2*SlabPhoton.cost (s n) u)/2:ℝ):ℂ) := by
    rw [←white_cylinder]
    exact integral_congr_ae ((partial_ae hx u (s n)).mono fun _ hu' =>
      congrArg (fun z => character (q*z)) hu')
  simp_rw [he] at ha
  have hc : Continuous (fun t : ℝ => Complex.exp ((-(q^2*t)/2:ℝ):ℂ)) := by fun_prop
  exact tendsto_nhds_unique ha ((hc.tendsto _).comp (hu.hasSum.comp hs))

end UV.SlabPhoton.Vacuum
