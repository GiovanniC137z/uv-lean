import UV.PauliFierzMixture
import UV.PauliFierzError

/-! The mixed transfer admits the actual finite-order coefficients with an integrable remainder. Every coefficient and each time integration is absolute. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

variable (L:Law)
def coefficient (n:ℕ) (t:ℝ) :=∫ r,B.coeff (L.slot r) n t vac ∂L.ν

theorem at_vac (n:ℕ) {t:ℝ} (b:0≤t):
    Controlled L.slot (fun r=>B.coeff (L.slot r) n t vac):=
  B.reg_coeff n (Family.vac L.slot_m) measurable_const b (fun _=>⟨b,le_rfl⟩)

theorem coefficient_int (n:ℕ) {t:ℝ} (b:0≤t):
    Integrable (fun r=>B.coeff (L.slot r) n t vac) L.ν:=by
  obtain ⟨m,C,p,l⟩:=B.at_vac L n b
  exact (p.integrate L).mono' m.aestronglyMeasurable (.of_forall l)

theorem series_int_depth (n:ℕ) {t:ℝ} (b:0≤t):
    Integrable (fun r=>B.series (L.slot r) e n t vac) L.ν ∧
    (∫ r,B.series (L.slot r) e n t vac ∂L.ν)=∑ k∈Finset.range n,e^k*B.coefficient L k t:=by
  let F:=fun k r=>e^k*B.coeff (L.slot r) k t vac
  have a:∀ k∈Finset.range n,Integrable (F k) L.ν:=fun k _=>(B.coefficient_int L k b).const_mul _
  refine ⟨integrable_finset_sum _ a,(integral_finset_sum _ a).trans ?_⟩
  exact Finset.sum_congr rfl fun k _=>integral_const_mul ..

theorem transfer_integrable (t:ℝ): Integrable (fun r=>B.transfer (L.slot r) e t) L.ν:=by
  refine (integrable_const (1:ℝ)).mono'
    (((B.transfer_m e t).comp L.slot_m).aestronglyMeasurable) (.of_forall fun r=>?_ )
  rw [Real.norm_eq_abs,←entry_vac]
  exact (B.entry_le _ _ _ vacuum).trans_eq v_norm

theorem expansion (j:ℕ) {t:ℝ} (b:0≤t):
    ∃ c:ℝ,0≤c ∧ ∀ g:ℝ,|g|≤1→
      |B.average g L t - ∑ k∈Finset.range (j+1),g^k*B.coefficient L k t| ≤ c*|g|^(j+1):=by
  obtain ⟨C,p,w⟩:=B.defect (j+1) (Family.vac L.slot_m) (measurable_const (a:=t))
    b (fun _=>⟨b,le_rfl⟩)
  refine ⟨∫ r,C (L.slot r) ∂L.ν,integral_nonneg (fun _=>p.nn _),fun g hg=>?_⟩
  obtain ⟨k,l⟩:=B.series_int_depth g L (j+1) b
  rw [average,←l,←integral_sub (B.transfer_integrable g L t) k,←integral_mul_const,←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((p.integrate L).mul_const _)
  refine .of_forall fun r=>?_
  rw [Real.norm_eq_abs,←entry_vac]
  exact w g hg r

end Charge

end UV.PauliFierz
