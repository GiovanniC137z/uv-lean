import UV.OpticalAngularVacuumAbsorb
import UV.OpticalAngularVacuumAngular

/-! An off-diagonal Wilson entry creates precisely one particle and one hole. The character on the creation term and the conjugate on its adjoint conserve the relabelled block on every flat angular bundle. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable {cal:Bool} (M:Model cal) (e:ℝ) {n:ℕ} {u:SpinFrame n} (h:unitFrame u)

open Lowest
variable (P Q:Finset (Signed n)→Prop)

theorem compress_creator (a:Adjacent P Q) (r:ℝ) (x y:Occupied n):
    creator M e h r (cut (sector P) x) y=creator M e h r x (cut (sector Q) y):=by
  unfold creator Link.mean
  apply integral_congr_ae
  filter_upwards with t
  rw [Link.kernel,Link.kernel,raise,raise]
  refine tsum_congr fun k=>?_
  rw [entry,entry]
  exact congrArg (_*·) (pass_two P Q a t x y k.1 k.2)

theorem hop_neutral:Preserves (zeroCharge n) (hop M e h):=by
  intro x y
  apply integral_congr_ae
  filter_upwards with r
  simp only [Chart.insert,zeroCharge,keep_at,AngularVacuum.interaction,Link.interaction]
  exact congrArg (_*·) (congrArg₂ (·+·)
    (compress_creator M e h neutral neutral net_adjacent r _ _)
    (congrArg conj (compress_creator M e h neutral neutral net_adjacent r _ _).symm))

theorem adds_pair (l:ℤ) (r:ℝ) (a b:fibres n) (c f:ℂ)
    (p:creator M e h r (Finsupp.single a c) (Finsupp.single b f)≠0):
    winding l 0 a.1=winding l 0 b.1+l:=by
  have g:=compress_creator M e h _ _ (adjacent l (winding l 0 b.1))
    r (Finsupp.single a c) (Finsupp.single b f)
  rw [FlightVacuum.singleton,FlightVacuum.singleton,if_pos rfl] at g
  by_contra k
  rw [if_neg k] at g
  apply p
  refine g.symm.trans ?_
  unfold creator Link.mean
  simp [Link.kernel,raise,entry]

theorem hop_modes (l j k:ℤ) (r:ℝ) (a b:fibres n) (c f:ℂ):
    let x:=Finsupp.single a c
    let y:=Finsupp.single b f
    let i:=winding l j a.1
    let m:=winding l k b.1
    blend i m l*creator M e h r x y+
      blend i m (-l)*conj (creator M e h r y x)=
    if j=k then AngularVacuum.interaction M e h r x y else 0:=by
  intro x y i m
  have g:conj (creator M e h r y x)≠0→winding l 0 a.1=winding l 0 b.1+ -l:=by
    intro s
    have p:=adds_pair M e h l r b a f c (fun t=>s (by rw [show creator M e h r y x=0 from t,map_zero]))
    linarith
  unfold i m
  rw [conserve (adds_pair M e h l r a b c f) j k,conserve g j k]
  split
  · rfl
  exact add_zero _

theorem equivariant (θ:ℝ) (l j:ℤ) (a b:fibres n) (c f:ℂ) (r:ℝ)
    (u:creator M e h r (Finsupp.single a c) (Finsupp.single b f)≠0):
    frequency θ l j a.1=frequency θ l j b.1+(l:ℝ):=by
  have s:=adds_pair M e h l r a b c f u
  simp only [frequency,winding,Int.cast_add]
  simp only [winding,zero_add] at s
  rw [s,Int.cast_add]
  ring

end UV.WilsonForm.AngularVacuum
