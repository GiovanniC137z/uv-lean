import UV.MagneticConversionMean

/-! Nonvanishing survives integration against a finite two-body packet. The real part is strictly positive for every nonzero compact source component. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.MovingGauss
local notation "S" => Spatial
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
local notation "X" => Lp ℂ 2 μ
variable {Λ:Type} [MeasurableSpace Λ] {η:Measure Λ}
local notation "N" => Lp ℂ 2 η
open ProbabilityTheory
variable {F:Free μ} {B:Chart μ η} {K:Core F B}
namespace Local
variable (Z:Local K)


def pairAmp (f:S→ℂ) (k:S):=f k • Z.average k

theorem pair_amp {f:S→ℂ} (h:Packet f):Integrable (Z.pairAmp f) mom ∧ MemLp (Z.pairAmp f) 2 mom:=by
  let C:=∫ l,‖relC l‖ ∂mom
  have m:AEStronglyMeasurable (Z.pairAmp f) mom:=(packet_int h).1.smul Z.average_m
  have q (k:S):‖Z.pairAmp f k‖≤C*‖f k‖:=by
    rw [pairAmp,norm_smul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (Z.average_le k) (norm_nonneg _)
  exact ⟨((packet_int h).norm.const_mul C).mono' m (.of_forall q),
    (packet_mem h).of_le_mul m (.of_forall q)⟩

theorem integral_positive {f:S→ℂ} (h:Packet f) (e:∃ k,f k≠0):
    0<∫ k,⟪Z.sourceAmp f K.vac k,Z.pairAmp f k⟫.re ∂mom:=by
  have g:=Z.source_bounds (packet_int h) (packet_mem h) K.vac
  have p:=(Z.pair_amp h).2
  have i:Integrable (fun k=>⟪Z.sourceAmp f K.vac k,Z.pairAmp f k⟫) mom:=
    (g.2.1.norm.integrable_mul p.norm).mono' (g.2.1.1.inner p.1) (.of_forall fun _=>norm_inner_le_norm ..)
  have s:Integrable (fun k=>⟪Z.sourceAmp f K.vac k,Z.pairAmp f k⟫.re) mom:=i.re
  have b (k:S):⟪Z.sourceAmp f K.vac k,Z.pairAmp f k⟫.re=
      ‖f k‖^2*⟪B.act (Z.poisson k) K.vac,Z.average k⟫.re:=by
    rw [sourceAmp,pairAmp,inner_smul_left,inner_smul_right,←mul_assoc,mul_comm (conj _),
      Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]
  rw [integral_pos_iff_support_of_nonneg
    (fun x=>by rw [b];exact mul_nonneg (sq_nonneg _) (Z.strict _).le) s]
  refine (support_pos h.1 e).trans_le (measure_mono ?_)
  intro k r
  rw [Function.mem_support,b]
  exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr r)) (Z.strict k).ne'

theorem signal [SecondCountableTopology (Lp ℂ 2 μ)] {f:S→ℂ} (h:Packet f) (e:∃ k,f k≠0):
    0<(pair (Z.classical f) (back (Z.pairAmp f))).re:=by
  have g:=Z.source_bounds (packet_int h) (packet_mem h) K.vac
  have p:=Z.pair_amp h
  have i:=(spatial_cs (back_vector g.1 g.2.1).1 (back_vector p.1 p.2).1).1
  have r:(pair (Z.classical f) (back (Z.pairAmp f))).re=
    ∫ c,⟪back (Z.sourceAmp f K.vac) c,back (Z.pairAmp f) c⟫.re:=(integral_re i).symm
  rw [r,real_back g.1 g.2.1 p.1 p.2]
  exact Z.integral_positive h e


end Local
end UV.Conversion
