import UV.ZeroKuboVacCycle
import UV.ContinueTwoBandFourierPhysicalPath

/-! Recombine all directed link phases for the actual two-band polygon. Only the charge multiplies the integrated background. The ordered onsite sign stays in the real amplitude. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)
  (B : Background R) {k : ℕ}
def wave (m σ g R q : ℝ) (B : Background R) (P : Path k) : ℂ :=
  signed m σ g R P * Complex.exp (((q*charge B P:ℝ):ℂ)*Complex.I)

theorem wave_meas (m σ g : ℝ) :
    Measurable (wave (k:=k) m σ g R q B) :=
  (signed_meas m σ g R _).complex_ofReal.mul
    ((((measurable_const.mul (charge_meas B _)).complex_ofReal).mul measurable_const).cexp)

theorem wave_norm (m σ g : ℝ) (P : Path k) :
    ‖wave m σ g R q B P‖=|signed m σ g R P| := by
  rw [wave,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem wave_re (m σ g : ℝ) (P : Path k) :
    (wave m σ g R q B P).re=realPart m σ g R q (read R B k) P := by
  rw [wave,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero,realPart,read]

def liftIndex (n : ℕ) := Equiv.arrowCongr (Equiv.refl (Fin n)) winding

theorem wave_identity (m σ g : ℝ) (w : Fin (2*k+2) → Wind) (v : Walk (2*k+2)) :
    wave m σ g R q B (w,v) = twoBandPhysicalPolygon k B.field B.scalarPart
      m q g σ (side R) (side R) (side R) (liftIndex _ w) v := by
  rw [twoBandPhysicalPolygon,Finset.prod_mul_distrib,←Complex.exp_sum]
  simp only [wave,
    signed,sign,stepsOf,cycle_step,Complex.ofReal_prod,charge,line,link,
    Complex.ofReal_mul,Complex.ofReal_sum,←Finset.mul_sum]
  congr 2
  have hi (i : Fin (2*k+2)) : liftIndex _ w i = winding (w i) := rfl
  simp only [hi]
  ring

include hs hg hR
theorem wave_int (k : ℕ) :
    Integrable (wave (k:=k) m σ g R q B) (words L R k) :=
  (absolute hs hg hR L (2*k+1)).1.mono' (wave_meas q B m σ g).aestronglyMeasurable
    (ae_of_all _ fun P => (wave_norm q B m σ g P).le)

theorem wave_cycle (k : ℕ) :
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith [abs_nonneg g])
    let hp := side_pos (zero_lt_one.trans_le hR)
    (∫ P,wave m σ g R q B P ∂words L R k) =
      twoBandSlabClosedCycle L B.cf B.cs hm q g hs hp hp hp k := by
  intro hm hp
  have h := (twoBand_slab_periodic_physical_paths L B.cf B.cs hm q g hs hp hp hp B.pf k).2
  have hi := wave_int hs hg hR L q B k
  unfold words polygons at hi ⊢
  rw [integral_prod _ hi,integral_countable' hi.integral_prod_left]
  simp only [count_real_singleton,one_smul,wave_identity]
  exact ((liftIndex _).tsum_eq _).trans h.tsum_eq

end UV.SlabPhoton.Vacuum
