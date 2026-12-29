import UV.CriticalWilsonPeriod
import UV.CriticalWilsonExact
import UV.CriticalWilsonOperator

/-! A single bound in the physical spin basis for a matrix with a periodized Gaussian envelope. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
variable (D:ChordFrame) {σ:ℝ} (hs:0<σ) (F:UV.BoundedHop.Field) (m:ℝ)

open private pair_integral from UV.CriticalWilsonSpin

theorem kernel_table :
    ∃ C:ℝ, 0≤C ∧ ∀ {σ:ℝ},0<σ → σ≤1 → ∀ (K:SlabKernel.Bounded SpinPoint)
      (P:ℝ),0≤P → (∀ x y, ‖K.val x y‖ₑ≤ENNReal.ofReal P * coat D.basis σ (y.1-x.1)) →
      ‖table (spinVolume D.basis) (blockBasis D) K‖ ≤ C * P / σ^3:=by
  obtain ⟨C,hC,H⟩:=coat_square D.basis
  have hv:=box_volume_pos D
  refine ⟨√(16*C*boxVolume D),sqrt_nonneg _,?_⟩
  intro σ hs h1 K P hp h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [table_sq,columns_cost,pair_integral D.basis (K.measurable.enorm.pow_const 2)]
  have b (x y:V) : (∑ i:Fin 4,∑ j:Fin 4,‖K.val (x,i) (y,j)‖ₑ^2) ≤
      ENNReal.ofReal (16*P^2) * coat D.basis σ (y-x)^2:=by
    apply (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>
      pow_le_pow_left' (h (x,i) (y,j)) 2))).trans_eq
    simp [mul_pow,ENNReal.ofReal_mul (by norm_num:0≤(16:ℝ)),ENNReal.ofReal_pow hp]
    ring
  have u (x:V) : (∫⁻ y, ∑ i:Fin 4,∑ j:Fin 4,‖K.val (x,i) (y,j)‖ₑ^2
      ∂cellVolume D.basis) ≤ ENNReal.ofReal (16*P^2) * ENNReal.ofReal (C/σ^6):=by
    apply (lintegral_mono (b x)).trans
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_left' (H hs h1 _) _
  apply (lintegral_mono u).trans_eq
  have H:cellVolume D.basis univ=ENNReal.ofReal (boxVolume D):=by
    rw [cellVolume,Measure.restrict_apply_univ,boxVolume,measureReal_def,
      ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]
  rw [lintegral_const,H,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    div_pow,mul_pow,sq_sqrt (by positivity)]
  congr 1
  ring


end UV.CriticalWilson
