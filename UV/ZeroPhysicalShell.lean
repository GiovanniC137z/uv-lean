import UV.ZeroStanding

/-! Nonzero carrier samples, with a spatial reciprocal vector in
the orthogonal three-plane. The first integer coordinate labels
the carrier circle. Both trigonometric orientations are retained. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)


structure CarrierCircle where
  t : TorusMode
  p : TorusMode
  ht : 0 < t 0
  hp : p 0 = 0
  spatial : p ≠ 0
  perpendicular : ⟪D.mom t,D.mom p⟫ = 0
  β : ℝ
  period : 0 < β
  base : ‖D.mom t‖ = 2*π/β
  u : UnitVector V
  timeOrth : ⟪D.mom t,u.val⟫ = 0
  spaceOrth : ⟪D.mom p,u.val⟫ = 0

variable {D} (C : CarrierCircle D) (n : ℕ)

def carrier (n : ℕ) := (n+1) • C.t

def spatialSq := ‖D.mom C.p‖^2

def sampleSq (n : ℕ) := ((n+1:ℝ)*‖D.mom C.t‖)^2

theorem sample_formula : sampleSq C n = (2*π*(n+1:ℝ)/C.β)^2 := by
  rw [sampleSq,C.base]; ring

theorem sample_positive : 0 < sampleSq C n := by
  have := C.period
  rw [sample_formula]
  positivity

theorem spatial_positive : 0 < spatialSq C := by
  have h : D.mom C.p ≠ 0 := fun he => C.spatial (D.mom_inj (he.trans D.zero.symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

theorem sample_monotone : Monotone (sampleSq C) := by
  intro i j h
  unfold sampleSq
  gcongr

theorem sample_unbounded : Tendsto (sampleSq C) atTop atTop := by
  have h : 0 < ‖D.mom C.t‖ := by rw [C.base]; have := C.period; positivity
  have ht : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hh := (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp (ht.const_mul_atTop h)
  exact hh.congr (fun n => by simp [Function.comp_apply,sampleSq,mul_comm])

theorem momentum_add (D : ChordFrame) (i j : TorusMode) :
    D.mom (i+j) = D.mom i + D.mom j := by
  rw [←sub_neg_eq_add,D.sub,show -j = 0-j by simp,D.sub,D.zero]
  simp

theorem carrier_momentum : D.mom (carrier C n) = (n+1:ℝ) • D.mom C.t := by
  unfold carrier
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,momentum_add,ih,Nat.cast_succ]
    simp only [add_smul,one_smul]

def side (b : Bool) := if b then carrier C n + C.p else carrier C n - C.p

theorem side_positive (b : Bool) : 0 < side C n b 0 := by
  have h := C.ht
  have h₀ : 0 < carrier C n 0 := by
    change 0 < (n+1) • C.t 0
    rw [nsmul_eq_mul]
    positivity
  cases b <;> simpa [side,C.hp] using h₀

theorem side_sq (b : Bool) : ‖D.mom (side C n b)‖^2 = sampleSq C n + spatialSq C := by
  have h : ⟪D.mom (carrier C n),D.mom C.p⟫ = 0 := by
    rw [carrier_momentum,real_inner_smul_left,C.perpendicular,mul_zero]
  have hn : ‖D.mom (carrier C n)‖^2 = sampleSq C n := by
    rw [carrier_momentum,norm_smul,Real.norm_of_nonneg (by positivity)]
    rfl
  unfold side spatialSq
  split
  · rw [momentum_add,norm_add_sq_real,h,hn,mul_zero,add_zero]
  · rw [D.sub,norm_sub_sq_real,h,hn,mul_zero,sub_zero]

theorem side_orth (b : Bool) : ⟪D.mom (side C n b),C.u.val⟫ = 0 := by
  have h : ⟪D.mom (carrier C n),C.u.val⟫ = 0 := by
    rw [carrier_momentum,real_inner_smul_left,C.timeOrth,mul_zero]
  cases b <;> simp [side,D.sub,momentum_add,inner_sub_left,inner_add_left,h,C.spaceOrth]

end UV.RelativeSoft.FlatPhoton