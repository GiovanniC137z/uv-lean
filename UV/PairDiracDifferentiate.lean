import UV.PairDiracDuration
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Every finite-section jet is obtained by differentiating the
untruncated two-record heat functional on a physical Hermitian
slice. The integrable derivative majorant is independent of the
background. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]
    {L m : ℝ} (d : ℕ) (hL : 0<L) (hm : 0<m)
    (V : ι → Mat J) (S : Finset ι)

def dominator (L m t : ℝ) :=
  ‖timeBill d S.card L m t‖ * (‖denomC⁻¹‖*(2*((∫ w,costR w)*costPacket V packet S)))

omit [Nonempty J] in
include hL hm in
theorem dominator_int : Integrable (dominator d V S L m) dt :=
  (bill_int d _ hL hm).norm.mul_const _

variable {B : Mat J} (h : IsHermitian B)
include h
theorem evolved_bound (L m t : ℝ) :
    ‖evolved d V S L m B t‖≤dominator d V S L m t := by
  rw [evolved_eq,norm_smul,Complex.norm_real,dominator]
  exact mul_le_mul_of_nonneg_left (closed_cost V S (hermitian_scale h _)) (norm_nonneg _)

include hL hm in
theorem evolved_int : Integrable (evolved d V S L m B) dt :=
  (dominator_int d hL hm V S).mono' (evolved_meas d V S L m h)
    (ae_of_all _ (evolved_bound d V S h L m))

variable {i : ι} (hi : i∉S) (hv : IsHermitian (V i))
include hi hv

theorem evolved_step (L m t : ℝ) :
    HasDerivAt (fun r : ℝ => evolved d V S L m (B+r • V i) t)
      (evolved d V (insert i S) L m B t) 0 := by
  let u := Real.sqrt t
  let U : ι → Mat J := fun j => (u:ℂ) • V j
  have he : U i=u • V i := by
    ext p q
    simp [U,Complex.real_smul]
  have hU : IsHermitian (U i) := by rw [he];exact hermitian_scale hv _
  have hd := coefficient_step .closed (hermitian_scale h u) U S hi hU
  have hh (r : ℝ) : u • B+r • U i=u • (B+r • V i) := by
    rw [he,smul_comm r u,smul_add]
  simp_rw [hh] at hd
  exact hd.const_smul (massWeight d L m t:ℂ)

theorem evolved_line (L m t r : ℝ) :
    HasDerivAt (fun y : ℝ => evolved d V S L m (B+y • V i) t)
      (evolved d V (insert i S) L m (B+r • V i) t) r := by
  have hd := evolved_step d V S (real_vary h hv r) hi hv L m t
  have hd' : HasDerivAt (fun y : ℝ => evolved d V S L m (B+r • V i+y • V i) t)
      (evolved d V (insert i S) L m (B+r • V i) t) (r-r) := by rw [sub_self];exact hd
  have he (y : ℝ) : r+(y-r)=y := by abel
  simpa only [add_assoc,←add_smul,he] using HasDerivAt.comp_sub_const r r hd'

include hL hm in
theorem duration_step :
    HasDerivAt (fun r : ℝ => ∫ t,evolved d V S L m (B+r • V i) t ∂dt)
      (∫ t,evolved d V (insert i S) L m B t ∂dt) 0 := by
  have hB (r : ℝ) := real_vary h hv r
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r => evolved d V S L m (B+r • V i))
    (F':=fun r => evolved d V (insert i S) L m (B+r • V i))
    (μ:=dt) (x₀:=0) (bound:=dominator d V (insert i S) L m) zero_lt_one
    (.of_forall fun r => evolved_meas d V S L m (hB r))
    (evolved_int d hL hm V S (hB 0))
    (evolved_meas d V _ L m (hB 0))
    (ae_of_all _ fun t r _ => evolved_bound d V _ (hB r) L m t)
    (dominator_int d hL hm V _)
    (ae_of_all _ fun t r _ => evolved_line d V S h hi hv L m t r)).2
  simpa only [zero_smul,add_zero] using hh

end UV.PairPlane.Diagonal
