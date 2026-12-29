import UV.PauliFierzFreeForm
import UV.PauliFierzClosedMultiplier
import UV.PauliFierzGraphLimit

/-! Exact identification with the common three-component momentum and square-root field-energy domain. The continuous embedding uses the graph norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

def physicalDomain (z:Fock) : Prop :=
  MemLp (diag (fun t=>√(E t)) z.val) 2 fock ∧ ∀ i,MemLp (diag (K i) z.val) 2 fock

theorem form_domain (z:Fock) :z∈Set.range (B.incl x e)↔physicalDomain z:=by
  rw [B.domain_range x e 0,B.domain_limit x 0]
  constructor
  · rintro ⟨u,h,c⟩
    obtain ⟨r,k⟩:=(B.free_columns x h.cauchySeq).mp c
    exact ⟨root_symbol.mem_limit h r,fun i=>(k_symbol i).mem_limit h (k i)⟩
  rintro ⟨r,k⟩
  obtain ⟨f,h,a⟩:=particles_state z
  have q:z.val=vec f:=Lp.ext (a.trans h.rep.symm)
  rw [q] at r k
  have l:Tendsto (fun n=>embed (h.trial_test n).ket) atTop (𝓝 z):=by
    apply tendsto_subtype_rng.mpr
    rw [q];exact h.trial_limit
  have t:∀ T:Config→ℝ,diag T (vec f)=ᵐ[fock] diag T f:=by
    intro T
    filter_upwards [h.rep] with y hy
    exact congrArg ((T y:ℂ)*·) hy
  exact ⟨_,l,(B.free_columns x l.cauchySeq).mpr
    ⟨root_symbol.trial_cauchy h (r.ae_eq (t _)),fun i=>
      (k_symbol i).trial_cauchy h ((k i).ae_eq (t _))⟩⟩

end Charge

end UV.PauliFierz
