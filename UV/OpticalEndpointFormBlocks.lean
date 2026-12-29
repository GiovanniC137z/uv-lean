import UV.OpticalEndpointFormAdjacent

/-! The full diagonal form reduces the pair projection. The interacting form reduces net charge, with no truncation of the electromagnetic Hilbert space. -/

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
variable (s:M.E.detPower<2) {u:SpinFrame n} (h:unitFrame u)

abbrev zeroCharge (n:ℕ):=keep (sector (neutral (n:=n)))
abbrev pairs (n:ℕ):=keep (sector (doublet (n:=n)))
abbrev blank (n:ℕ):=(place (vac n)).comp (piece (vac n))

theorem sector_diag {P:Finset (Signed n)→Prop} (p:Within P):
    Preserves (keep (sector P)) (diag M d j e n):=by
  intro x y
  rw [split_diag,split_diag,projected_flat d j (energy M) (energy_positive M) (sector P) x y,
    shift_electro M d e P p x y]

theorem charge_hop (g:ℝ):Preserves (zeroCharge n) (hop M d e s h g):=by
  intro x y
  unfold hop interaction Chart.potential
  apply integral_congr_ae
  filter_upwards with r
  simp only [Chart.insert,zeroCharge,keep_at,offBlock,Link.interaction]
  exact congrArg ((d.f r:ℂ)*·) (congrArg₂ (·+·)
    (slide M e s h neutral neutral net_adjacent g r _ _)
    (congrArg conj (slide M e s h neutral neutral net_adjacent g r _ _).symm))

theorem charge_form (g t:ℝ):Preserves (zeroCharge n) (fieldQ M d j e s h g t):=by
  intro x y
  rw [fieldQ,shifted,shifted,charge_hop M d e s h g x y]
  have a:=sector_diag M d j e (n:=n) within_net x y
  have b:=projected_inner d (sector neutral) x y
  exact congrArg₂ (·+·) (congrArg (·+_) a) (congrArg ((t:ℂ)*·) b)

theorem vacuum_only (g:ℝ) (x:C ℂ) (y:C (Occupied n)):
    hop M d e s h g (place (vac n) x) y=hop M d e s h g (place (vac n) x) (pairs n y):=by
  have a:=single_kept (sector (·=∅)) (i:=vac n) rfl x
  unfold hop interaction Chart.potential
  apply integral_congr_ae
  filter_upwards with r
  have w:=slide M e s h doublet (·=∅) pair_adjacent g r (y.val r) ((place (vac n) x).val r)
  rw [←keep_at (sector (·=∅)),a] at w
  have z (v:Occupied n):partner M e s h g r ((place (vac n) x).val r) v=0:=
    no_raise (turn M g) e s h (x.val r) r v
  change (d.f r:ℂ)*(partner M e s h g r ((place (vac n) x).val r) (y.val r)+
    conj (partner M e s h g r (y.val r) ((place (vac n) x).val r)))=
      (d.f r:ℂ)*(partner M e s h g r ((place (vac n) x).val r) ((pairs n y).val r)+
        conj (partner M e s h g r ((pairs n y).val r) ((place (vac n) x).val r)))
  rw [z,z,pairs,keep_at,w]

end Lowest

end UV.WilsonForm
