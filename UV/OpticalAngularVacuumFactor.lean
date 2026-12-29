import UV.OpticalAngularVacuumIntrinsic

/-! The strictly positive trace and its upper bound are intrinsic to the density. Any two square-summable preparations of that density give the same absolutely convergent sum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
open ContinuousLinearMap

variable {D I:Type} [AddCommGroup D] [Module ℂ D] {ι:D→ₗ[ℂ] X}
    (q:I→D→D→ℂ) (c:∀ i,Closed ι (q i)) (s T:ℝ) (f:I→H→L[ℂ]X)

theorem by_blocks {u:ℕ×I→ℂ} (a:Summable (fun y=>‖u y‖)):
    ∑' y,u y=∑' j,∑' i,u (i,j):=
  ((Equiv.prodComm I ℕ).tsum_eq u).symm.trans a.of_norm.prod_symm.tsum_prod

def unnormalized (v:ℕ→H):=entry q c s T (fun k i=>f i (v k))

theorem same_value {v w:ℕ→H} {ρ:H→L[ℂ]H} (p:0≤T)
    (a:Summable (fun i=>‖v i‖^2)) (d:Summable (fun i=>‖w i‖^2))
    (r:Represents v ρ) (k:Represents w ρ)
    (y:Summable (fun z=>‖unnormalized q c s T f v z‖))
    (z:Summable (fun z=>‖unnormalized q c s T f w z‖)):
    ∑' i,unnormalized q c s T f v i=∑' i,unnormalized q c s T f w i:=by
  rw [by_blocks y,by_blocks z]
  exact tsum_congr fun j=>same_entry (c j) s p (f j) a d r k

variable (b:HilbertBasis ℕ ℂ H) (ρ:H→L[ℂ]H)

def Intrinsic:Prop:=
  ∃ z:ℝ,0<z ∧ z≤exp (T*s)*∑' i,⟪ρ (b i),b i⟫.re ∧
    (∃ v:ℕ→H,Summable (fun i=>‖v i‖^2) ∧ Represents v ρ) ∧
    ∀ v:ℕ→H,Summable (fun i=>‖v i‖^2)→Represents v ρ→
      Summable (fun i=>‖unnormalized q c s T f v i‖) ∧ HasSum (unnormalized q c s T f v) (z:ℂ)

theorem live_columns {v:ℕ→H} (u:Density b ρ) (r:Represents v ρ):∃ k,0<‖v k‖^2:=by
  obtain ⟨S,ns,h,_,_,_⟩:=density_root b u
  by_contra! k
  have e (i:ℕ):v i=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp ((k i).antisymm (sq_nonneg _)))
  have z (x:H):S.adjoint x=0:=by
    have j:=r x
    simp only [e,inner_zero_left,norm_zero,zero_pow (by decide:2≠0)] at j
    have t:=apply_norm_sq_eq_inner_adjoint_left S.adjoint x
    rw [adjoint_adjoint,h] at t
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (t.trans (j.unique hasSum_zero)))
  have w:S.adjoint=0:=ContinuousLinearMap.ext z
  exact ns (by rw [←adjoint_adjoint S,w,map_zero])

theorem intrinsic (t:∀ i,Trial ι (q i)) (p:0≤T)
    (m:∀ v,HasSum (fun i=>‖f i v‖^2) (‖v‖^2)) (u:Density b ρ):
    Intrinsic q c s T f b ρ:=by
  obtain ⟨S,_,_,a,r,g⟩:=density_root b u
  let v:=fun i=>S (b i)
  obtain ⟨h,z,k,d,l⟩:=bound_trace q c s T (fun i j=>f j (v i)) t p
    (fun i=>m (v i)) a (live_columns b ρ u r)
  refine ⟨z,d,l.trans_eq (congrArg (_*·) (tsum_congr g)),⟨v,a,r⟩,?_⟩
  intro w y e
  have n:=(bound_trace q c s T (fun i j=>f j (w i)) t p (fun i=>m (w i)) y
    (live_columns b ρ u e)).1
  refine ⟨n,?_⟩
  have j:HasSum (unnormalized q c s T f v) (z:ℂ):=k
  exact ((same_value q c s T f p y a e r n h).trans j.tsum_eq) ▸
    (show Summable (unnormalized q c s T f w) from n.of_norm).hasSum

end UV.WilsonForm.AngularVacuum
