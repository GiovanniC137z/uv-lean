import UV.PhotonLimitSplitCompare

/-! One periodic spatial cell with fixed material parameters. The Maxwell zero mode remains omitted throughout. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison


structure Cell where
  R:ℝ
  a:ℝ
  m:ℝ
  σ:ℝ
  g:ℝ
  q:ℝ
  hr:1≤R
  ha:0<a
  hs:0<σ
  hg:2*|g|<m

namespace Cell
variable (S:Cell)
theorem pos:0<S.R:=zero_lt_one.trans_le S.hr

def params (L:ℝ):Params:=⟨S.m,S.σ,S.g,S.R,L,S.q,S.hs,S.hg,S.hr⟩
def W (L:ℝ):Weight (white Key):=slab S.pos S.ha S.hs S.hg S.hr L S.q
def photon (L:ℝ):Input→ₗ[ℝ] (S.W L).law.H:=neutral S.pos S.ha S.hs S.hg S.hr L S.q
def Z (L:ℝ):=(S.W L).mass
theorem Z_pos (L:ℝ):0<S.Z L:=(S.W L).large
def target (u:Input):Sheet Sample where
  j:=actual S.pos S.ha
  mj:=exact_meas S.pos S.ha
  p:=whiteMap canonical u
  mp:=(Lp.stronglyMeasurable _).measurable

def raw (L:ℝ) (u:Input):ℂ:=∫ x,(S.params L).weight (S.target u) x ∂white Key

def char (L:ℝ) (u:Input):ℂ:=(S.W L).law.weyl (S.photon L u)
theorem normalize (L:ℝ) (u:Input):S.char L u=S.raw L u/(S.Z L:ℂ):=by
  change (S.W L).law.weyl ((S.W L).test (whiteMap canonical u))=_
  rw [Weight.characteristic]
  apply congrArg (·/(S.Z L:ℂ))
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm (character (whiteMap canonical u x)) ((S.W L).f x:ℂ)

end Cell
end UV.PhotonLimit
