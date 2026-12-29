import UV.CriticalWilsonChordLaw

/-! An explicit polynomial-size net on the fixed flat torus chart and on the growing ball of displacements. The depth controls both the radius and the mesh. -/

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

theorem four_norm {x:V} {A:ℝ} (ha:0≤A) (b:∀ i,|x i|≤A):‖x‖≤2*A:=by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>pow_le_pow_left₀ (norm_nonneg (x i)) (show ‖x i‖≤A from b i) 2)).trans
  simp
  nlinarith

variable (C:ℝ) (L:ℕ)
def width (r:ℝ):=⌈(C+1)/r^(12+L)⌉₊
abbrev Grid (r:ℝ):=↥(modeBox (width C L r))
instance grid_nonempty : Nonempty (Grid C L r):=
  ⟨⟨0,(mem_modeBox _ _).mpr fun i=>by simp⟩⟩

def site (i:Grid C L r):V:=r^L • UV.ChargedDirichlet.modeVector i.val

include hr r1 in
theorem net (x:V) (hx:‖x‖≤C/r^12) :
    ∃ i:Grid C L r, ‖x-site C L i‖≤2*r^L:=by
  let a (j:Fin 4):=x j/r^L
  let k:TorusMode:=fun j=>⌊a j⌋
  have e (j:Fin 4):|a j-(k j:ℝ)|≤1:=by
    dsimp only [k]
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [Int.lt_floor_add_one (a j)]
  have m (j:Fin 4):(k j).natAbs≤width C L r:=by
    have l:|a j|≤C/r^(12+L):=by
      rw [show a j=x j/r^L from rfl,abs_div,abs_of_pos (by positivity:0<r^L),pow_add,←div_div]
      exact div_le_div_of_nonneg_right ((PiLp.norm_apply_le x j).trans hx) (by positivity)
    have u:|(k j:ℝ)|≤(width C L r:ℝ):=by
      apply le_trans _ (Nat.le_ceil _)
      have g: (1:ℝ)≤1/r^(12+L):=by
        rw [le_div_iff₀ (by positivity),one_mul]
        exact pow_le_one₀ hr.le r1
      rw [add_div]
      have b:=abs_sub_le (k j:ℝ) (a j) 0
      rw [sub_zero,sub_zero,abs_sub_comm] at b
      linarith only [b,e j,l,g]
    have v:|k j|≤(width C L r:ℤ):=by exact_mod_cast u
    rw [abs_le] at v
    omega
  refine ⟨⟨k,(mem_modeBox _ _).mpr m⟩,four_norm (by positivity) (fun j=>?_)⟩
  change |x j-r^L*(k j:ℝ)|≤r^L
  rw [show x j-r^L*(k j:ℝ)=r^L*(a j-(k j:ℝ)) by dsimp [a];field_simp,
    abs_mul,abs_of_pos (by positivity:0<r^L)]
  exact mul_le_of_le_one_right (by positivity) (e j)


end UV.CriticalWilson
