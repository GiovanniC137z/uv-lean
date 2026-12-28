import UV.ZeroKuboVacCollection
import UV.ZeroKuboVacCharacteristic

/-! The instantaneous Coulomb action. Its time integral is the squared L² norm of the combined signed density. The zero-mean Gauss inverse acts only on nonzero spatial modes. Splitting into scalar and transverse coordinates gives the exact Gaussian factorization. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {I : Type} [Fintype I] (b : I → ℝ) (P : I → Packet)
    {R a : ℝ} (hr : 0<R) (ha : 0<a)

def gaussForm (R a : ℝ) (b : I → ℝ) (P : I → Packet) (k : Mode) :=
  (∑ r, ‖chargeDensity R a b P k r‖^2) / freq R k ^2
def gaussAction (R a : ℝ) (b : I → ℝ) (P : I → Packet) := ∑' k,gaussForm R a b P k

theorem gauss_mode (a : ℝ) (k : Mode) (r : Bool) :
    (∑' j : Tone,temporal (collective hr a b P) (k,scalar r,j)^2) =
      ‖chargeDensity R a b P k r‖^2 / freq R k ^2 := by
  simp only [density_row,mul_pow,tsum_mul_left,(clock_sum (chargeDensity R a b P k r)).tsum_eq,
    inv_pow,div_eq_mul_inv]
  exact mul_comm ..

include ha
theorem gauss_value : HasSum (gaussForm R a b P)
    (∑' i,temporal (collective hr a b P) i ^2) := by
  let u := temporal (collective hr a b P)
  have hu : Summable (fun i => u i ^2) := (split_sum (collective_sum b P hr ha)).2
  have he (k : Mode) : (∑' i : Port × Tone,u (k,i)^2)=gaussForm R a b P k := by
    rw [(hu.prod_factor k).tsum_prod,tsum_fintype,port_sum,gaussForm,Finset.sum_div]
    have hv (d : Ray) (j : Tone) : u (k,ray d,j)=0 := by simp [u,temporal,ray]
    simp only [hv,zero_pow (by decide : 2≠0),tsum_zero,Finset.sum_const_zero,add_zero]
    exact Finset.sum_congr rfl fun r _ => gauss_mode b P hr a k r
  rw [hu.tsum_prod]
  exact hu.prod.hasSum.congr_fun fun k => (he k).symm

theorem scalar_gaussian (q : ℝ) :
    (∫ x,character (q*isonormal canonical (temporal (collective hr a b P)) x) ∂white Key) =
      (exp (-(q^2*gaussAction R a b P)/2):ℂ) := by
  have hu := (split_sum (collective_sum b P hr ha)).2
  rw [Complex.ofReal_exp,gaussAction,(gauss_value b P hr ha).tsum_eq]
  exact white_character _ hu q

theorem factor (q : ℝ) :
    let u := collective hr a b P
    (∫ x,character (q*isonormal canonical u x) ∂white Key) =
      (exp (-(q^2*gaussAction R a b P)/2):ℂ) *
        (∫ x,character (q*isonormal canonical (spatial u) x) ∂white Key) := by
  intro u
  have hu : Summable (fun i => u i ^2) := collective_sum b P hr ha
  have h := split_sum hu
  have he : (∑' i,u i ^2)=(∑' i,spatial u i ^2)+gaussAction R a b P := by
    rw [gaussAction,(gauss_value b P hr ha).tsum_eq,←h.1.tsum_add h.2]
    exact tsum_congr fun i => (split_square u i).symm
  exact (white_character u hu q).trans (by
    rw [show (∫ x,character (q*isonormal canonical (spatial u) x) ∂white Key) = _
      from white_character _ h.1 q,Complex.ofReal_exp,←Complex.exp_add,he]
    congr 1
    push_cast
    ring)

end UV.SlabPhoton.Vacuum
