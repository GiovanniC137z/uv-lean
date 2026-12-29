import UV.HeatBulkRotationWire
import UV.HeatBulkCosine

/-! Simultaneous translations force orthogonality of distinct unsigned frequencies. Inversion removes the remaining skew covariance between sine and cosine. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open scoped Classical
namespace Action
variable (A:Action)
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)
variable (k l:MeanZeroMode) (v w:V)
local notation "X" => readingMode hr hR ha m e
local notation "Q" => photon hr hR ha m e
include hm

omit hm in
theorem transfer (d:V):
    Real.cos (turn R d k)*⟪X k v,X l w⟫+Real.sin (turn R d k)*⟪X (mate k) v,X l w⟫=
    Real.cos (turn R d l)*⟪X k v,X l w⟫-Real.sin (turn R d l)*⟪X k v,X (mate l) w⟫:=by
  let t:=slide R d
  have a:=t.pair (m:=m) hr hR ha e k l v w (slides hr hR ha e d)
  have b:=t.pair (m:=m) hr hR ha e k (mate l) v w (slides hr hR ha e d)
  let Z:=t.c k • X k v + t.s k • X (mate k) v
  have h:⟪Z,X l w⟫=t.c l*⟪X k v,X l w⟫-t.s l*⟪X k v,X (mate l) w⟫:=by
    rw [←a,←b,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right,twin]
    change ⟪Z,X l w⟫=t.c l*(t.c l*⟪Z,X l w⟫+t.s l*⟪Z,X (mate l) w⟫)-
      t.s l*(t.c (mate l)*⟪Z,X (mate l) w⟫+t.s (mate l)*⟪Z,X l w⟫)
    rw [show t.c (mate l)=t.c l by simp [t,slide,turn_neg],
      show t.s (mate l)= -t.s l by simp [t,slide,turn_neg]]
    linear_combination -⟪Z,X l w⟫*t.unit l
  unfold Z at h
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at h
  exact h

theorem orthogonal (b:l≠k):⟪X k v,X l w⟫=0:=by
  by_cases s:l=mate k
  · subst l
    have a:=invert.pair (m:=m) hr hR ha e k (mate k) v w (inverts hr hR ha hm e)
    simp only [invert,zero_smul,add_zero,real_inner_smul_left,real_inner_smul_right] at a
    have t:=parity k
    unfold forward at t
    rw [if_congr t rfl rfl] at a
    split_ifs at a <;> linarith
  by_contra g
  have f (d:V):Real.cos (turn R d k)=Real.cos (turn R d l):=by
    have a:=transfer (m:=m) hr hR ha e k l v w d
    have t:=transfer (m:=m) hr hR ha e k l v w (-d)
    have j (i:MeanZeroMode):turn R (-d) i= -turn R d i:=by simp [turn]
    simp only [j,Real.cos_neg,Real.sin_neg] at t
    exact mul_right_cancel₀ g (by linarith)
  exact (unique_cos hr k l f).elim b s

end Action
end Volume
end UV.HeatBulk
