import UV.ParityAnalyticIntegrated
import UV.ParityAnalyticSection
import UV.ParityAnalyticFiniteSpectrum

/-! Bounded proper-time windows for the parity determinant.
The independent outgoing and returning photon variables are
differentiated on the same minimally gauged Dirac square. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.Operator RealInnerProductSpace
open UV.SectorPlane Classical
variable {n : ℕ} (G : Covariance n) {l r : ℝ}
def heatWeight (t : ℝ) := parityHeatPhase G.phase t/2

theorem weight_int (hl : 0<l) (r : ℝ) : IntegrableOn (heatWeight G) (Icc l r) := by
  apply Integrable.div_const
  refine (integrable_const ((n:ℝ)/l) (μ:=volume.restrict (Icc l r))).mono'
    (heat_measurable G.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (heat_bound G.measurable G.bound (hl.trans_le ht.1)).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl ht.1)

variable {K : Type} [Fintype K] [DecidableEq K] (p : K → ScalarMomentum)
  (Q : ScalarMomentum) (u : UnitVector ScalarMomentum)
local notation "U" => plane p Q u
local notation "V" => plane p (-Q) u
local notation "D" => slashGrid p

def logWindow (l r : ℝ) :=
  generating spinTrace D U V (heatWeight G) l r

theorem source_hessian (hl : 0<l) (r : ℝ) (hQ : ⟪u.val,Q⟫=0) :
    jet (logWindow G p Q u l r)=
      ∫ t in Icc l r,heatWeight G t*
        (∑ i,∑ j,if p j=p i+Q then pairHeat Q u t (p i) else 0) := by
  rw [logWindow,window_hessian (spinTrace (K:=K)) spin_cyclic D U V (weight_int G hl r),window]
  simp_rw [section_jet Q u _ p hQ]

theorem slash_self (k : ScalarMomentum) : (diracSlash k)ᴴ=diracSlash k := by
  simp only [diracSlash,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    fun i => (euclideanGamma_isHermitian i).eq,Complex.star_def,Complex.conj_ofReal]

theorem physical_slice (x : ℝ) :
    IsHermitian (flatten (D+x • U+x • V)) := by
  have hd (a b : K) : (D a b)ᴴ=D b a := by
    rw [slashGrid,diagonal_apply,diagonal_apply]
    by_cases h : a=b
    · simp [h,slash_self]
    simp [h,Ne.symm h]
  have hp (a b : K) : (V a b)ᴴ=U b a := by
    rw [plane_back,plane_front]
    split
    · exact slash_self _
    simp
  have hn (a b : K) : (U a b)ᴴ=V b a := by rw [←hp b a,conjTranspose_conjTranspose]
  change (flatten (D+x • U+x • V))ᴴ=_
  ext i j
  rw [Matrix.conjTranspose_apply,flatten_apply,flatten_apply]
  change ((D+x • U+x • V) j.1 i.1)ᴴ i.2 j.2=_
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.conjTranspose_add,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul,star_trivial,hd,hp,hn,add_right_comm]
  rfl

end UV.ParityFinish
