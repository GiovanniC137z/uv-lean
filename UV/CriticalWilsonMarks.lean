import UV.CriticalWilsonTable

/-! A kth Wilson mark costs only (σM)ᵏ over the σ⁻³ Hilbert–Schmidt scale. The estimate is independent of the electric coupling. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
variable (D:ChordFrame) {σ:ℝ} (hs:0<σ) (F:UV.BoundedHop.Field) (m:ℝ)
open UV.RelativeSoft.Chord

variable {M:ℝ} (hm:0≤M) (a:∀ x,‖F.A x‖≤M)

include hs hm a in
theorem lift_mark (n:ℕ) (e:ℝ) (x z:V) (i j:Fin 4) :
    ‖marked n σ e F.A x z i j‖ ≤ price (n+1) * (σ*M)^n * shell σ z:=by
  rw [phase_marks,norm_mul,phase_mark_norm,abs_neg]
  have hspin : ‖spinKernel σ z i j‖ ≤ liftSize σ z := by
    rw [← spinHS_norm hs]
    exact PiLp.norm_apply_le (spinHS σ z) (i,j)
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (line_size a x z) n)
    hspin (norm_nonneg _) (by positivity)).trans
  have h:=widen hs (v:=z) (z:=z) (by simpa using hs.le) (n+1)
  rw [liftSize,mul_pow]
  convert mul_le_mul_of_nonneg_left h (by positivity:0≤M^n/σ^2) using 1
  · ring
  · field_simp
    ring

include hs hm a in
theorem entry_mark (n:ℕ) (e:ℝ) (x y:V) (i j:Fin 4):
    ‖entry D.basis F n σ e x y i j‖ₑ ≤
      ENNReal.ofReal (price (n+1)*(σ*M)^n)*coat D.basis σ (y-x):=by
  apply enorm_tsum_le_tsum_enorm.trans
  rw [coat,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_mul
    (mul_nonneg (price_pos _).le (by positivity))]
  exact ENNReal.ofReal_le_ofReal (lift_mark hs F hm a ..)

theorem price_all :
    ∃ C:ℕ→ℝ, (∀ n,0≤C n) ∧ ∀ {σ:ℝ} (hs:0<σ),σ≤1 → ∀ (F:UV.BoundedHop.Field)
    {M:ℝ}, 0≤M → (∀ x,‖F.A x‖≤M) → ∀ n e,
      ‖jetOp D.basis hs F n e‖≤C n*(σ*M)^n/σ^3 ∧
      ‖hop D hs F m n e‖≤C n*(σ*M)^n/σ^3:=by
  obtain ⟨B,hB,H⟩:=kernel_table D
  let c:=1+‖(m:ℂ)⁻¹‖
  refine ⟨fun n=> c*B*price (n+1),fun n=>mul_nonneg (by unfold c;positivity)
    (price_pos _).le,?_⟩
  intro σ hs h1 F M hm a n e
  let K:=UV.BoundedHop.kernel D.basis hs F n e
  have h:=H hs h1 K (price (n+1)*(σ*M)^n) (mul_nonneg (price_pos _).le (by positivity))
    (fun x y=>entry_mark D hs F hm a n e x.1 y.1 x.2 y.2)
  have p := norm_nonneg (table (spinVolume D.basis) (blockBasis D) K)
  have g: c*‖table (spinVolume D.basis) (blockBasis D) K‖ ≤
      c*B*price (n+1)*(σ*M)^n/σ^3:=
    (mul_le_mul_of_nonneg_left h (by unfold c;positivity:0≤c)).trans_eq (by ring)
  constructor
  · exact (op_le_table (spinVolume D.basis) (blockBasis D) K).trans
      ((le_mul_of_one_le_left p (le_add_of_nonneg_right (norm_nonneg _))).trans g)
  rw [hop,jetTable,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) p).trans g


end UV.CriticalWilson
