import UV.CriticalWilsonBendError
import UV.CriticalWilsonMeshError

/-! From the grid to all base points in a containing ball and all displacements. Very long chords are controlled directly by the quadratic weight. -/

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

structure Interpolate (C:ℝ) (L:ℕ) (r σ W:ℝ) (A:V→V):Prop where
  one:1≤W
  base:1≤C
  pos:0<r
  cap:r≤1
  hs:0<σ
  hσ:σ≤1
  small:r^L≤σ
  wide:24≤L
  coarse:Coarse A (W/r^12)
  levels:∀ (i:Grid C L r) (j:Fin 4),r*|A (site C L i) j|≤W
  slopes:∀ (i k:Grid C L r) (j t:Fin 4),‖site C L k‖*|bend A (site C L i) (site C L k) (osAxis t) j|≤
    W*gauge r σ (site C L k)

variable (p:Interpolate C L r σ W A)
include p

theorem Interpolate.mesh_point (x:V) (hx:‖x‖≤C):∃ i:Grid C L r,‖x-site C L i‖≤2*r^L:=by
  apply net p.pos p.cap
  exact hx.trans ((le_div_iff₀ (pow_pos p.pos 12)).mpr (mul_le_of_le_one_right
    (zero_le_one.trans p.base) (pow_le_one₀ p.pos.le p.cap)))

theorem Interpolate.field_bound (x:V) (hx:‖x‖≤C):‖A x‖≤4*W/r:=by
  obtain ⟨i,b⟩:=p.mesh_point x hx
  have h:=p.pos
  have w:=zero_lt_one.trans_le p.one
  have a:‖A (site C L i)‖≤2*(W/r):=by
    apply four_norm (by positivity)
    exact fun j=>(le_div_iff₀' h).mpr (p.levels i j)
  have l:‖A x-A (site C L i)‖≤2*W:=by
    apply (p.coarse.lip _ _).trans
    apply (mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left
      (mesh_small p.pos p.cap p.wide) (by norm_num))) (by positivity)).trans_eq
    field_simp
  have e:W≤W/r:=(le_div_iff₀ h).mpr (mul_le_of_le_one_right w.le p.cap)
  rw [mul_div_assoc]
  linarith only [a,l,e,norm_sub_norm_le (A x) (A (site C L i))]

theorem Interpolate.bend_bound (x z:V) (hx:‖x‖≤C) (j t:Fin 4):
    ‖z‖*|bend A x z (osAxis t) j|≤
      9*W*(1/r+√(σ/r^3))*grow σ z:=by
  have h:=p.pos
  have w:=zero_lt_one.trans_le p.one
  have k:=grow_one σ z
  have g:=grow_pos σ z
  have e:1≤1/r:=(le_div_iff₀ h).mpr (by rw [one_mul];exact p.cap)
  have f:W≤W*(1/r)*grow σ z:=(le_mul_of_one_le_right w.le e).trans
    (le_mul_of_one_le_right (by positivity) k)
  by_cases hz:‖z‖≤1/r^12
  · obtain ⟨i,b⟩:=p.mesh_point x hx
    obtain ⟨m,d⟩:=net p.pos p.cap C L z
      (hz.trans (div_le_div_of_nonneg_right p.base (by positivity)))
    apply (bend_compare p.coarse x z (site C L i) (site C L m) (osAxis t) j).trans
    have a:=grow_near p.hs (d.trans (mul_le_mul_of_nonneg_left p.small (by norm_num)))
    have v:=mesh_pay p.pos p.cap p.wide w.le b d hz
    have u:W*gauge r σ (site C L m) ≤ W*(√(σ/r^3)*(9*grow σ z)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (sqrt_nonneg _)) w.le
    linarith only [f,v,(p.slopes i m j t).trans u,w]
  have b:‖z‖≤‖z‖^2*r^12:=by
    have l:1≤‖z‖*r^12:=(div_le_iff₀ (by positivity)).mp (le_of_not_ge hz)
    nlinarith only [mul_le_mul_of_nonneg_left l (norm_nonneg z)]
  apply (mul_le_mul_of_nonneg_left (bend_le p.coarse x z (osAxis t) j) (norm_nonneg _)).trans
  apply (grow_far p.hs p.hσ w.le b h).trans
  exact mul_le_mul_of_nonneg_right (by
    have l:=le_mul_of_one_le_right w.le e
    linarith only [l,w,mul_nonneg w.le (sqrt_nonneg (σ/r^3))]) g.le


end UV.CriticalWilson
