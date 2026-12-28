import UV.ZeroKuboVacComplex
import UV.ContinueTwoBandSlabPositive

/-! The real logarithm used below gives exactly the ordinary relative vacuum determinant. In particular the closed-path series does not introduce an auxiliary model with a different photon law. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)
  (B : Background R)

include hs hg hR
theorem closed_value (k : ℕ) :
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith [abs_nonneg g])
    let hp := side_pos (zero_lt_one.trans_le hR)
    (contribution m σ g R L q (read R B k) : ℂ) =
      twoBandSlabClosedCycle L B.cf B.cs hm q g hs hp hp hp k / (k+1) := by
  intro hm hp
  let z := twoBandSlabClosedCycle L B.cf B.cs hm q g hs hp hp hp k
  have he : z = conj z := twoBand_slab_closed_cycle_real L B.cf B.cs hm q g hs hp hp hp
    (fun t u x => B.pf t x u) k
  have h0 : z.im=0 := by
    have h := congrArg Complex.im he
    rw [Complex.conj_im] at h;linarith
  have hc : (z.re:ℂ) = z := Complex.ext rfl (by simp [h0])
  have hr : (∫ P,(wave m σ g R q B P).re ∂words L R k)=z.re := by
    have h : (∫ P,(wave m σ g R q B P).re ∂words L R k)=
        (∫ P,wave m σ g R q B P ∂words L R k).re :=
      integral_re (wave_int hs hg hR L q B k)
    exact h.trans (congrArg Complex.re (wave_cycle hs hg hR L q B k))
  simp only [wave_re] at hr
  rw [contribution,Complex.ofReal_div,hr,hc,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one]

theorem determinant {I : Type*} [DecidableEq I] (b : HilbertBasis I ℂ (Lp ℂ 2 (slab L R))) :
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith [abs_nonneg g])
    let hp := side_pos (zero_lt_one.trans_le hR)
    let U := twoBandSlabOperator true L B.cf B.cs hm q g hs hp hp hp
    let V := twoBandSlabOperator false L B.cf B.cs hm q g hs hp hp hp
    schurNuclearDet (fun i => V.adjoint (b i)) (fun i => U (b i)) =
      (Real.exp (logAt m σ g R L q (read R B)):ℂ) := by
  intro hm hp U V
  have h : |g|<m := by linarith [abs_nonneg g]
  have he := (twoBand_slab_relative_cycle_value L B.cf B.cs q hs hp hp hp b h).2.1
  refine he.trans ?_
  rw [Complex.ofReal_exp,logAt,Complex.ofReal_neg,Complex.ofReal_tsum]
  congr 2
  exact tsum_congr fun k => (closed_value hs hg hR L q B k).symm

end UV.SlabPhoton.Vacuum
