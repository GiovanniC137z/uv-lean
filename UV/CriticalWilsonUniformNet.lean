import UV.CriticalWilsonInterpolate

/-! Uniform random majorants with all integer moments. No independence between grid readouts or auxiliary probability spaces is required. -/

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
open UV.RelativeSoft.Chord
variable {A:V→V} {W R σ:ℝ}
variable {C:ℝ} {L:ℕ}

variable (s:ℝ) {ε:ℝ} (hε:0<ε)

def meshBudget (D:ChordFrame) (C s ε:ℝ) (L n:ℕ):=
  (errorCost D s)^n*initial n+fieldBill D C L s ε n+bendBill D C L s ε n

include hε in
theorem sampled_net (base:1≤C) (wide:24≤L) (t:DepthPoint) (hs:0<σ) (cap:σ≤1)
    (small:t.val^L≤σ):
    ∃ U:Sample→ℝ,Budget (meshBudget D C s ε L) U ∧ (∀ X,1≤U X) ∧
      ∀ X,Interpolate C L t.val σ (U X/t.val^ε) (field D s t.val X):=by
  let r:=t.val
  have p:0<r:=t.property.1
  have q:r≤1:=t.property.2
  have b:=error_one D s
  let U (X:Sample):=max (max (errorCost D s*chordSize X) (peak (levels D C L s r) r ε X))
    (peak (bends D C L s r σ) r ε X)
  have a:Budget (meshBudget D C s ε L) U:=((initial_budget.scale
    (zero_le_one.trans b)).max (field_bill D p q C L base s ε hε)).max
      (bend_bill D p q C L base s ε hε hs cap)
  have one (X:Sample):1≤U X:=(one_le_mul_of_one_le_of_one_le b (chordSize_one X)).trans
    ((le_max_left ..).trans (le_max_left ..))
  refine ⟨U,a,one,fun X=>?_⟩
  have h:U X≤U X/r^ε:=(le_div_iff₀ (by positivity)).mpr <|
    mul_le_of_le_one_right (a.nn X) (rpow_le_one p.le q hε.le)
  have l:errorCost D s*chordSize X≤U X/r^ε:=le_trans
    ((le_max_left ..).trans (le_max_left ..)) h
  have d:=physical_coarse D s t X
  have e:=div_le_div_of_nonneg_right l (pow_pos p 12).le
  refine ⟨(one_le_mul_of_one_le_of_one_le b (chordSize_one X)).trans l,base,p,q,hs,cap,
    small,wide,⟨d.nn.trans e,d.smooth,fun x=>(d.first x).trans e,fun x=>(d.second x).trans e⟩,?_,?_⟩
  · intro i j
    apply (le_div_iff₀' (rpow_pos_of_pos p ε)).mpr
    have h₁: r^ε*|levels D C L s r (i,j) X|≤U X:=
      (peak_le (levels D C L s r) ε X (i,j)).trans ((le_max_right ..).trans (le_max_left ..))
    rw [levels,abs_mul,abs_of_pos p] at h₁
    exact h₁
  intro i k j m
  have g:=gauge_pos p hs (site C L k)
  have h₁: r^ε*|bends D C L s r σ ((i,m),(k,j)) X|≤U X:=
    (peak_le (bends D C L s r σ) ε X ((i,m),(k,j))).trans (le_max_right ..)
  dsimp only [bends] at h₁
  rw [abs_mul,abs_of_nonneg (div_nonneg (norm_nonneg _) g.le),div_mul_eq_mul_div] at h₁
  exact (div_le_iff₀ g).mp ((le_div_iff₀' (rpow_pos_of_pos p ε)).mpr h₁)


end UV.CriticalWilson
