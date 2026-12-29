import UV.CriticalWilsonBudget

/-! Arbitrarily small loss for a polynomial number of Gaussian observations. The observations can be fully correlated. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds UV.WilsonCharge ProbabilityTheory UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open scoped NNReal Classical

variable {I:Type} [Fintype I] [Nonempty I] (Y:I→Sample→ℝ)

def peak (r ε:ℝ) : Sample→ℝ := Finset.univ.sup' Finset.univ_nonempty
  (fun i X=>r^ε*|Y i X|)

theorem peak_le (ε:ℝ) (X:Sample) (i:I):
    r^ε*|Y i X|≤peak Y r ε X:=by
  exact Finset.le_sup' (s:=Finset.univ) (fun i X=>r^ε*|Y i X|) (Finset.mem_univ i) X

def height (ε:ℝ) (K n:ℕ):= n+⌈(K:ℝ)/ε⌉₊
def peakCost (ε A C:ℝ) (K n:ℕ) := 1+A*moment C (height ε K n)

include hr r1 in
theorem peak_budget {ε A C:ℝ} (hε:0<ε) {K:ℕ}
    (size:(Fintype.card I:ℝ)≤A/r^K) (H:∀ i,Normal C (Y i)):
    Budget (peakCost ε A C K) (peak Y r ε):=by
  have po (X:Sample):0≤peak Y r ε X:=(show 0≤r^ε*|Y (Classical.arbitrary I) X| by positivity).trans
    (peak_le Y ε X _)
  apply budget_dominate po (Finset.measurable_sup' Finset.univ_nonempty
    fun i _=>((H i).meas.abs.const_mul _))
  intro n
  let p:=height ε K n
  have h: (K:ℝ)≤ε*(p:ℝ):=by
    rw [mul_comm,←div_le_iff₀ hε]
    apply (Nat.le_ceil _).trans
    exact Nat.cast_le.mpr (Nat.le_add_left ..)
  have l: (r^ε)^p≤r^K:=by
    rw [←rpow_mul_natCast hr.le,←rpow_natCast r K]
    exact rpow_le_rpow_of_exponent_ge hr r1 h
  let f (X:Sample):=∑ i,(r^ε)^p*|Y i X|^p
  have m (i:I):Integrable (fun X=>(r^ε)^p*|Y i X|^p) (commonGaussian 4):=
    ((H i).integrable p).const_mul _
  have mf:Integrable f (commonGaussian 4):=integrable_finset_sum _ (fun i _=>m i)
  refine ⟨fun X=>1+f X,(integrable_const _).add mf,?_,fun X=>?_⟩
  · rw [integral_add (integrable_const _) mf,show (∫ _:Sample,(1:ℝ) ∂commonGaussian 4)=1 by simp]
    unfold peakCost
    apply add_le_add le_rfl
    unfold f
    rw [integral_finset_sum _ (fun i _=>m i)]
    apply (Finset.sum_le_sum (fun i _=>show (∫ X,(r^ε)^p*|Y i X|^p ∂commonGaussian 4)≤
      r^K*moment C p from by
        rw [integral_const_mul]
        exact mul_le_mul l ((H i).bound p) (integral_nonneg fun _=>by positivity) (by positivity))).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp size) (moment_nonneg _ _)
  rcases le_total (peak Y r ε X) 1 with h₀|h₀
  · exact (pow_le_one₀ (po _) h₀).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>by positivity))
  apply (pow_le_pow_right₀ h₀ (show n≤p from Nat.le_add_right ..)).trans
  apply le_add_of_nonneg_of_le (by norm_num: (0:ℝ)≤1)
  obtain ⟨i,hi,e⟩:=Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i=>r^ε*|Y i X|)
  rw [peak,Finset.sup'_apply,e,mul_pow]
  exact Finset.single_le_sum (f:=fun j=>(r^ε)^p*|Y j X|^p) (fun _ _=>by positivity) hi


end UV.CriticalWilson
