import UV.OpticalEndpointFormConserved

/-! Every Fourier density jump first removes a mode and then inserts its same-species translate. The full electrostatic form commutes with charge and pair-sector projections. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder Decay
variable {cal:Bool} (M:Model cal) (d:Chart) (j:ℤ) (e:ℝ) {n:ℕ}

open scoped Classical
variable (P:Finset (Signed n)→Prop) (u:Within P)
include u

theorem shift_jump (a:NonzeroMode) (i:Signed n) (x:Occupied n) (b:fibres n):
    jump (translateMode a) signedUnit i (cut (sector P) x) b=
      if P b.1 then jump (translateMode a) signedUnit i x b else 0:=by
  obtain ⟨S,γ⟩:=b
  let k:=translateMode a i
  change (signedUnit i:ℂ)*creator k (annihilator i (embed _ (cut (sector P) x))) (S,γ)=
    if P S then (signedUnit i:ℂ)*creator k (annihilator i (embed _ x)) (S,γ) else 0
  simp only [creator_apply,annihilator_apply,embed_at,cut_at,sector]
  by_cases h:k∈S
  · by_cases w:i∈S.erase k
    · simp [h,toggle,w]
    have l:=u i k rfl S h w
    simp only [if_pos h,toggle,if_neg w,l]
    split <;>simp
  simp [h]

theorem shift_density (a:NonzeroMode) (x:Occupied n) (b:fibres n):
    density (translateMode a) signedUnit (cut (sector P) x) b=
      if P b.1 then density (translateMode a) signedUnit x b else 0:=by
  have t (v:Occupied n): density (translateMode a) signedUnit v b=
      ∑' i,jump (translateMode a) signedUnit i v b:=by
    rw [density_sum,←basis_pair,inner_sum]
    rw [tsum_eq_sum (s:=active v) (fun i hi=>by simp [jump,idle v hi])]
    exact Finset.sum_congr rfl fun i _=>basis_pair ..
  rw [t,t]
  simp_rw [shift_jump P u]
  split <;> simp [*]

theorem shift_inner (a:NonzeroMode) (x y:Occupied n):
    ⟪density (translateMode a) signedUnit (cut (sector P) x),density (translateMode a) signedUnit y⟫=
     ⟪density (translateMode a) signedUnit x,density (translateMode a) signedUnit (cut (sector P) y)⟫:=by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro b
  rw [shift_density P u,shift_density P u]
  split <;>simp

theorem shift_electro :Preserves (keep (sector P)) (d.potential (electro M e n)):=by
  intro x y
  unfold Chart.potential
  apply integral_congr_ae
  filter_upwards with r
  rw [Chart.insert,Chart.insert,keep_at,keep_at,electro,Width.square,Width.square]
  exact congrArg ((d.f r:ℂ)*·) (tsum_congr fun a=>by rw [Width.term,Width.term,shift_inner P u])

end Lowest

end UV.WilsonForm
