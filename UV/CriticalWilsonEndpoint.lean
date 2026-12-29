import UV.CriticalWilsonFract

/-! The endpoint bound on each of the four original orthonormal unit vectors. Both terms of the Wilson derivative are retained. -/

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

def ramp (r σ:ℝ) := 1/r + √(σ/r^3)

variable {D:ChordFrame} (p:Interpolate C L r σ W A) (h:contains D C) (hp:LatticePeriodic D.basis A)

theorem bend_inner (a:Coarse A R) (u:UnitVector V) (x z:V):
    (∫ t in (0:ℝ)..1,t*⟪z,fderiv ℝ A (x+t • z) u.val⟫) =
      ∑ j:Fin 4,z j*bend A x z u j:=by
  let g (j:Fin 4) (t:ℝ):=z j * (t*(fderiv ℝ A (x+t • z) u.val) j)
  have b (j:Fin 4):IntervalIntegrable (g j) volume 0 1:=
    ((continuous_const (y:=z j)).mul (a.path_cont x z u j)).intervalIntegrable 0 1
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ j:Fin 4,g j t := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct (𝕜:=ℝ) z,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change t*((fderiv ℝ A (x+t • z) u.val) j*star (z j))=g j t
      rw [star_trivial]
      exact mul_left_comm _ _ _ |>.trans (by dsimp [g];ring)
    _ = ∑ j:Fin 4, ∫ t in (0:ℝ)..1,g j t :=
      intervalIntegral.integral_finset_sum (f:=g) (s:=Finset.univ) (fun j _=>b j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact intervalIntegral.integral_const_mul (z j) (fun t=>t*(fderiv ℝ A (x+t • z) u.val) j)

include p h hp in
theorem sampled_gradient:Gradient σ A (40*W*ramp r σ):=by
  intro x z i
  let u:=osAxis i
  have w:=zero_lt_one.trans_le p.one
  have l:=p.pos
  have g:=grow_one σ z
  have g':=grow_pos σ z
  have f:Continuous (fun t:ℝ=>⟪u.val,A (x+t • z)⟫):=
    continuous_const.inner (𝕜:=ℝ) (p.coarse.smooth.continuous.comp
      (continuous_const.add (continuous_id'.smul continuous_const)))
  have a:Continuous (fun t:ℝ=>t*⟪z,fderiv ℝ A (x+t • z) u.val⟫):=
    continuous_id'.mul (continuous_const.inner (𝕜:=ℝ)
      (((p.coarse.smooth.continuous_fderiv (by simp)).comp
        (continuous_const.add (continuous_id'.smul continuous_const))).clm_apply continuous_const))
  rw [slopeChord,intervalIntegral.integral_add (f.intervalIntegrable _ _) (a.intervalIntegrable _ _),
    bend_inner p.coarse]
  have one:|∫ t in (0:ℝ)..1,⟪u.val,A (x+t • z)⟫|≤4*W/r:=by
    rw [←Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=4*W/r) _).trans (by simp)
    intro t _
    rw [Real.norm_eq_abs]
    apply (abs_real_inner_le_norm _ _).trans
    rw [u.property,one_mul]
    exact all_points p h hp _
  have b (j:Fin 4):|z j*bend A x z u j|≤9*W*ramp r σ*grow σ z:=by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right (show |z j|≤‖z‖ from PiLp.norm_apply_le z j)
      (abs_nonneg _)).trans
    exact all_bends p h hp x z j i
  have m:= (Finset.abs_sum_le_sum_abs (fun j:Fin 4=>z j*bend A x z u j) Finset.univ).trans
    (Finset.sum_le_sum (fun j _=>b j))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at m
  apply (abs_add_le _ _).trans
  apply (add_le_add one m).trans
  change _≤40*W*ramp r σ*grow σ z
  have u₁:1/r≤ramp r σ:=le_add_of_nonneg_right (sqrt_nonneg _)
  have d:0<ramp r σ:=(by positivity:0<1/r).trans_le u₁
  have v:1/r≤ramp r σ * grow σ z:=u₁.trans (le_mul_of_one_le_right d.le g)
  rw [one_div] at v
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left v w.le]


end UV.CriticalWilson
