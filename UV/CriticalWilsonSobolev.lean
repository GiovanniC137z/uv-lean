import UV.CriticalWilsonDifference
import UV.CriticalWilsonDirection

/-! A bound on the endpoint translation cost gives a weighted estimate on arbitrary finite subsets of the physical Fourier basis, without assuming summability of its gradient. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
open UV.ChargeGrowth
variable {D:ChordFrame} {m:ℝ} (hm:0<m)
open UV.FurtherCurvatureShell
variable (p:Point D) (e:ℝ) (u:V)

def flow (m:ℝ) (i:Ix):= mass (hop D p.hs p.F m 0 e).2 i

theorem delta_mass (j:Ix):
    mass (deltaTable p e u m) j=(‖phase (momentum D j) (-u)-1‖)^2*flow p e m j:=by
  unfold flow mass
  simp_rw [delta_read,norm_mul,mul_pow,tsum_mul_left]

def ShiftCost (m L:ℝ) : Prop := ∀ (i:Fin 4) (t:ℝ), |t|≤p.σ →
    ‖deltaTable p e (step i t) m‖≤|t| * L

variable {L:ℝ}

theorem finite_slope (h:ShiftCost p e m L) (i:Fin 4) (S:Finset Ix):
    ∑ j∈S, ‖momentum D j i‖^2*flow p e m j≤L^2:=by
  have lim:=tendsto_finset_sum S (fun j _=>(step_limit i (momentum D j)).mul_const (flow p e m j))
  apply le_of_tendsto lim
  have w:∀ᶠ t:ℝ in 𝓝[≠] 0, |t|≤p.σ:=
    (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (ge_mem_nhds (by simpa using p.hs: |(0:ℝ)|<p.σ))
  filter_upwards [w,self_mem_nhdsWithin] with t ht tn
  have ht0:0 < |t|:=abs_pos.mpr tn
  have a:=pow_le_pow_left₀ (norm_nonneg _) (h i t ht) 2
  have g:=mul_le_mul_of_nonneg_left ((low_cap (deltaTable p e (step i t) m) S).trans a)
    (sq_nonneg |t|⁻¹)
  rw [low,Finset.mul_sum] at g
  simp_rw [delta_mass,←mul_assoc,←mul_pow,inv_mul_cancel_left₀ ht0.ne'] at g
  exact g

theorem finite_sobolev (h:ShiftCost p e m L) (S:Finset Ix):
    ∑ j∈S, ‖momentum D j‖^2*flow p e m j≤4*L^2:=by
  have g:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>finite_slope p e h i S
  rw [Finset.sum_comm] at g
  simp only [EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  simpa using g


end UV.CriticalWilson
