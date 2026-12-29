import UV.CriticalWilsonHigher
import UV.CriticalWilsonTwice
import UV.ZeroHeatRestore

/-! The exact real chiral Fredholm family of the full four-spinor Wilson operator on the specified Euclidean plane. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
variable (D:ChordFrame) {σ:ℝ} (hs:0<σ) (F:UV.BoundedHop.Field) (m:ℝ)

abbrev hop := jetTable D.basis hs F (blockBasis D) m

theorem chiral (hp:LatticePeriodic D.basis F.A): Chiral (hop D hs F m 0):=by
  refine ⟨(table_smooth ..).1,fun _=>rfl,?_,?_⟩
  · intro x i
    have u:matrixEntry (hop D hs F m 0 x).2 i i =
        -⟪blockBasis D i,minusHop D hs x m F.ha (blockBasis D i)⟫:=by
      rw [hop,table_read,minus_apply,inner_neg_right,neg_neg]
      rfl
    rw [u, full_blocks D hs x m F.ha hp]
    cases i <;> rfl
  · intro x i j
    rw [hop,table_read,table_read,inner_smul_right,inner_smul_right,map_mul,
      map_inv₀,Complex.conj_ofReal,inner_conj_symm,←ContinuousLinearMap.adjoint_inner_left,
      full_skew hs x F.ha hp,ContinuousLinearMap.neg_apply,inner_neg_left,mul_neg]

theorem actual (ha:ContDiff ℝ ∞ F.A) (hp:LatticePeriodic D.basis F.A):
    (fun e=>(scalarDet D hs F m e:ℂ))=restoredHS ∘ hop D hs F m 0:=
  funext (scalarDet_eq D hs F m ha hp)

theorem mass_read (x:ℝ) (i:Ix):
    mass (hop D hs F m 0 x).2 i =
      ‖(m:ℂ)⁻¹‖^2 * ‖fullHop D.basis hs x F.ha (spinVector D 4 (blockOrder i))‖^2:=by
  have H:=column_norm (spinVolume D.basis) (blockBasis D) (fullKernel D.basis hs x F.ha) i
  rw [mass,← block_vector]
  simp_rw [hop,table_read,inner_smul_right,norm_mul,mul_pow]
  rw [tsum_mul_left]
  exact congrArg (_ * ·) H.tsum_eq


end UV.CriticalWilson
