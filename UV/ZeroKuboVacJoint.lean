import UV.ZeroKuboVacPanels
import UV.ZeroKuboVacRowCost
import UV.ZeroKuboVacCouple
import UV.ZeroKuboIsonormal

/-! The unprojected Wilson current is defined on the same probability space as the free tests. Its jointly measurable version agrees in L² at every individual path, including all integer lifts. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a : ℝ} (hr : 0<R) (ha : 0<a) {k : ℕ}

def truncated (hr : 0<R) (a : ℝ) (n : ℕ) (p : Path k × Sample) :=
  cylinder (trunc n) (feature hr a p.1) p.2
def finiteCurrent (hr : 0<R) (a : ℝ) (n : ℕ) (P : Path k) : Lp ℝ 2 (white Key) :=
  ∑ i∈trunc n,summand canonical (feature hr a P) i
def fullCurrent (hr : 0<R) (a : ℝ) (P : Path k) :=
  isonormal canonical (feature hr a P)

theorem partial_meas (a : ℝ) (k n : ℕ) :
    Measurable (truncated (k:=k) hr a n) :=
  Finset.measurable_sum _ fun i _ => ((feature_meas hr a k i).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)

theorem finite_ae (a : ℝ) (n : ℕ) (P : Path k) :
    (finiteCurrent hr a n P : Sample → ℝ) =ᵐ[white Key] fun x => truncated hr a n (P,x) :=
  partial_ae canonical _ _

include ha
theorem current_limit (P : Path k) :
    Tendsto (fun n => finiteCurrent hr a n P) atTop (𝓝 (fullCurrent hr a P)) :=
  (summand_summable canonical _ (feature_sum hr ha P)).hasSum.comp trunc_limit

theorem joint (k : ℕ) :
    ∃ J : Path k × Sample → ℝ,Measurable J ∧
      ∀ P,(fullCurrent hr a P : Sample → ℝ) =ᵐ[white Key] fun x => J (P,x) :=
  joint_rep (F:=fun n (P : Path k) => finiteCurrent hr a n P)
    (G:=fun P => fullCurrent hr a P) (partial_meas hr a k) (finite_ae hr a) (current_limit hr ha)

def actual (hr : 0<R) (ha : 0<a) (k : ℕ) := (joint hr ha k).choose
theorem exact_meas (k : ℕ) : Measurable (actual hr ha k) := (joint hr ha k).choose_spec.1
theorem exact_ae (P : Path k) :
    (fullCurrent hr a P : Sample → ℝ) =ᵐ[white Key] fun x => actual hr ha k (P,x) :=
  (joint hr ha k).choose_spec.2 P

theorem phase_L2 (P : Path k) :
    Tendsto (fun n => ∫ x,(truncated hr a n (P,x)-actual hr ha k (P,x))^2 ∂white Key)
      atTop (𝓝 0) := by
  have he (n) := (norm_as_square (finite_ae hr a n P) (exact_ae hr ha P)).2
  simp_rw [he]
  simpa using ((current_limit hr ha P).sub (tendsto_const_nhds (x:=fullCurrent hr a P))).norm.pow 2

end UV.SlabPhoton.Vacuum
