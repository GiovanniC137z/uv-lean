import UV.PhotonLimitLinearLimit
import UV.PhotonLimitSlots
import UV.PhotonLimitSusceptibility

/-! First volume step. At fixed spatial radius the actual neutral vacuum slabs have a common subsequential law for all finite-free-variance linear tests, with the same Maxwell comparison. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open scoped Classical
variable {R a m σ g C:ℝ} (hr:0<R) (ha:0<a) (hs:0<σ) (hg:2*|g|<m)
  (hR:1≤R) (L q:ℝ)


abbrev Input:=Slots Key

def neutral (hs:0<σ) (hg:2*|g|<m) (hR:1≤R) (T q:ℝ):
    Input→ₗ[ℝ] (slab hr ha hs hg hR T q).law.H:=
  (slab hr ha hs hg hR T q).test.comp (whiteMap canonical).toLinearMap

include hs hg hR
theorem estimates (hC:0≤C) (hb:(∑' k,price m σ g R k)≤C) (e:52192*C*q^2<1):
    let P:=(slab hr ha hs hg hR L q).law
    let X:=neutral hr ha hs hg hR L q
    Maxwell P (52192*C*q^2) X ∧ ∀ v:Input,Controlled P (X v) (risk (52192*C*q^2) (‖v‖^2)):=by
  intro P X
  have h (u:Input):P.mean (X u)=0 ∧ Between (52192*C*q^2) (‖u‖^2) (‖X u‖^2) ∧
      Controlled P (X u) (risk (52192*C*q^2) (‖u‖^2)):=by
    have l:=slab_bounds hr ha hs hg hR L q hC hb e (slot_sum u).summable
    have z:standard u=‖u‖^2:=(slot_sum u).tsum_eq
    rw [z] at l
    exact l
  exact ⟨fun u=>⟨(h u).1,(h u).2.1⟩,fun u=>(h u).2.2⟩

theorem long_slab (hC:0≤C) (hb:(∑' k,price m σ g R k)≤C) (e:52192*C*q^2<1)
    (T:ℕ→ℝ) (a:ℕ→Input):
    let D:=fun n=>(slab hr ha hs hg hR (T n) q).law
    ∃ r:ℕ→ℕ,StrictMono r ∧ ∃ P:Law,∃ A:Chart (D ∘ r) P Basis,∃ x:Input→L[ℝ] P.H,
      (∀ u,A.Match (fun n=>neutral hr ha hs hg hR (T (r n)) q u) (x u)) ∧
      Maxwell P (52192*C*q^2) x ∧
      ∀ i,Tail P (x (a i)) (allowance (52192*C*q^2) (‖a i‖^2)):=by
  intro D
  haveI:TopologicalSpace.SeparableSpace Input:=slots_separable Key
  have v (n:ℕ):=estimates hr ha hs hg hR (T n) q hC hb e
  exact linear_extract D (fun n=>neutral hr ha hs hg hR (T n) q)
    (fun n=>(v n).1) (fun n=>(v n).2) e a


end UV.PhotonLimit
