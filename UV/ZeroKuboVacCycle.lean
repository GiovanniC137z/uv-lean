import UV.ZeroKuboVacBounds

/-! The alternating trace has even length 2k+2. We work with the real part for each word before summing over the lifts. The reality of the full cycle is proved separately. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Path (k : ℕ) := Polygon (2*k+2)
abbrev Lines := ∀ k : ℕ,Path k → ℝ
def phases (J : Lines) := ∀ k,Measurable (J k)
def read (R : ℝ) (B : Background R) : Lines := fun _ P => charge B P
theorem read_meas {R : ℝ} (B : Background R) : phases (read R B) := fun _ => charge_meas B _

def price (m σ g R : ℝ) (k : ℕ) := bill m σ g R (2*k+1)
def words (L R : ℝ) (k : ℕ) := polygons L R (2*k+2)
instance (L R : ℝ) (k : ℕ) : SigmaFinite (words L R k) := by unfold words;infer_instance

def realPart (m σ g R q : ℝ) {k : ℕ} (J : Path k → ℝ) (P : Path k) :=
  signed m σ g R P * Real.cos (q * J P)
def contribution (m σ g R L q : ℝ) {k : ℕ} (J : Path k → ℝ) :=
  (∫ P, realPart m σ g R q J P ∂words L R k) / ((k:ℝ)+1)

def logAt (m σ g R L q : ℝ) (J : Lines) := -(∑' k,contribution m σ g R L q (J k))

variable {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)
  {k : ℕ} {J : Path k → ℝ} (hj : Measurable J)

theorem real_le (m σ g R q : ℝ) (J : Path k → ℝ) (P : Path k) :
    ‖realPart m σ g R q J P‖ ≤ |signed m σ g R P| := by
  rw [Real.norm_eq_abs,realPart,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem real_meas (m σ g R q : ℝ) (h : Measurable J) :
    Measurable (realPart m σ g R q J) :=
  (signed_meas m σ g R _).mul ((measurable_const.mul h).cos)

theorem divide_down (x : ℝ) (k : ℕ) : ‖x/((k:ℝ)+1)‖ ≤ ‖x‖ := by
  rw [norm_div,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)+1)]
  exact div_le_self (norm_nonneg _) (by simp)

include hs in
theorem price_nn (m g R : ℝ) (k : ℕ) : 0≤price m σ g R k := bill_nn hs ..

include hs hg
theorem uniform_budget :
    ∃ C : ℝ,0≤C ∧ ∀ R : ℝ,1≤R →
      Summable (price m σ g R) ∧ (∑' k,price m σ g R k) ≤ C := by
  obtain ⟨C,hC,h⟩ := fees hs hg
  refine ⟨C,hC,fun R hR => ?_⟩
  obtain ⟨_,hb,hb'⟩ := h R hR
  have hi : Function.Injective (fun k : ℕ => 2*k+1) := by intro a b e;dsimp at e;omega
  have hu : Summable (price m σ g R) := hb.comp_injective hi
  exact ⟨hu,(hu.tsum_le_tsum_of_inj (g:=bill m σ g R) _ hi (fun i _ => bill_nn hs m g R i)
    (fun _ => le_rfl) hb).trans hb'⟩

include hR
theorem price_sum : Summable (price m σ g R) := by
  obtain ⟨_,_,h⟩ := uniform_budget hs hg
  exact (h R hR).1

include hj
theorem real_int : Integrable (realPart m σ g R q J) (words L R k) :=
  (absolute hs hg hR L (2*k+1)).1.mono' (real_meas m σ g R q hj).aestronglyMeasurable
    (ae_of_all _ (real_le m σ g R q J))

theorem cycle_le : ‖contribution m σ g R L q J‖ ≤ capacity L R * price m σ g R k := by
  apply (divide_down ..).trans
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (real_int hs hg hR L q hj).norm
    (absolute hs hg hR L (2*k+1)).1 (real_le m σ g R q J)).trans (absolute hs hg hR L (2*k+1)).2

end UV.SlabPhoton.Vacuum
