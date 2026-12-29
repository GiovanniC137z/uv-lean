import UV.OpticalEndpointFormFloor

/-! Separate the exact positive Coulomb square from the angular, photon and matter terms. All nonvacuum configurations cost at least min(m,d), including pure photon excitations. -/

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

def vac (n:ℕ):fibres n:=(∅,0)
abbrev probe (d:Chart) (n:ℕ):=read d (vac n)
def threshold:=min M.m M.d
def energy (k:fibres n):=free M.m (maxwell M) k
def electro (n:ℕ):Form (Occupied n):=(poisson M e).square translateMode signedUnit

theorem positive_threshold:0<threshold M:=lt_min M.hm M.hd
theorem energy_positive (k:fibres n):0≤energy M k:=
  add_nonneg (mul_nonneg M.hm.le (Nat.cast_nonneg _)) (maxwell_nn M _)
theorem energy_gap (k:fibres n) (h:k≠vac n):threshold M≤energy M k:=by
  by_cases a:k.1=∅
  · have p:k.2≠0:=fun g=>h (Prod.ext a g)
    exact (min_le_right ..).trans ((maxwell_ground M _ p).trans
      (le_add_of_nonneg_left (mul_nonneg M.hm.le (Nat.cast_nonneg _))))
  have p:(1:ℝ)≤k.1.card:=by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr a)
  exact (min_le_left ..).trans ((le_mul_of_one_le_right M.hm.le p).trans
    (le_add_of_nonneg_right (maxwell_nn M _)))

theorem electro_reg (n:ℕ):Regular (embed _) (electro M e n):=
  (poisson M e).regular translateMode signedUnit unit_le

theorem split_diag (x y:C (Occupied n)):
    diag M d j e n x y=flat d j (energy M) x y+d.potential (electro M e n) x y:=by
  have a:=d.insert_int (regular_level (energy_positive M (n:=n))).fibre x y
  have b:=d.insert_int (ang_reg d j (embed _)).fibre x y
  have c:=d.insert_int (electro_reg M e n).fibre x y
  rw [flat,diag,Chart.diagonal,Chart.diagonal]
  have g:(fun r=>d.insert (diagonalBlock M d j e n) r x y)=fun r=>
      d.insert (fun _=>level (energy M)) r x y+
       (d.insert (angularPart d j (embed _)) r x y+d.insert (electro M e n) r x y):=by
    funext r
    simp only [Chart.insert,diagonalBlock,base,angularPart,electro,mul_add]
    rfl
  unfold Chart.potential
  have w:=integral_add a (b.add c)
  simp only [Pi.add_apply] at w
  rw [g,w,integral_add b c]
  ring

theorem flat_le (x:C (Occupied n)): (flat d j (energy M) x x).re≤(diag M d j e n x x).re:=by
  have a:=electro_reg M e n
  rw [split_diag,Complex.add_re,d.potential_re a.fibre]
  exact le_add_of_nonneg_right (integral_nonneg_of_ae
    (radial_ae.mono fun _ hr=>mul_nonneg (d.pos hr).le (a.2.2.2 _ hr _)))

end Lowest

end UV.WilsonForm
