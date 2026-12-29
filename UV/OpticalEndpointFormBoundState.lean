import UV.OpticalEndpointFormAmplitude
import UV.OpticalEndpointFormWindow
import UV.OpticalEndpointFormSeparation

/-! An explicit positive window at each fixed charge and sector. The upper trial bound comes from the exact vacuum channel. The orthogonal excitation cost survives the full Wilson perturbation. -/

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
variable {g t μ:ℝ}
  (r:Relative (entrance d n) (diag M d j e n) (hop M d e s h 1) t)
  (l:|g|<window (β d j) (threshold M) t)
  (c:Closed (entrance d n) (fieldQ M d j e s h g t))
  (f:Bottom (entrance d n) (fieldQ M d j e s h g t) μ)

theorem blank_full (g t:ℝ) (x y:C ℂ):
    fieldQ M d j e s h g t (place (vac n) x) (place (vac n) y)=
    bare d j x y+(t:ℂ)*⟪rad d x,rad d y⟫:=by
  rw [fieldQ,shifted,blank_entry,read_place,hop,blank_hop,add_zero,
    show entrance d n=joint d (fibres n) from rfl,slot_inner,read_place]

theorem blank_size (g t:ℝ) (x:C ℂ):
    (fieldQ M d j e s h g t (place (vac n) x) (place (vac n) x)).re=
    (bare d j x x).re+t*‖rad d x‖^2:=by
  rw [blank_full,Complex.add_re,Complex.re_ofReal_mul,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

include f in
theorem upper :μ≤β d j+t:=by
  rw [←sub_le_iff_le_add]
  apply (reference d j).2.compare
  intro x nrm
  have a:=f.lower (place (vac n) x)
  rw [blank_size,show entrance d n=joint d (fibres n) from rfl,slot_norm,nrm,one_pow,
    mul_one,mul_one] at a
  exact sub_le_iff_le_add.mpr a

include r l
theorem rel :Relative (entrance d n) (diag M d j e n) (hop M d e s h g) t:=
  perturbation M d j e s h r (lt_min_iff.mp l).1.le

theorem escape_floor (x:C (Occupied n)):
    (β d j+t+threshold M/2)*‖entrance d n x‖^2≤(fieldQ M d j e s h g t x x).re+
      threshold M*‖probe d n x‖^2:=by
  rw [fieldQ,shifted_re,linear_hop M d e s h g,Complex.re_ofReal_mul]
  exact escape (reference d j).1 (positive_threshold M) r.1 l (sq_nonneg _) (sq_nonneg _)
    ((flat_bound d j (energy M) (energy_positive M) (vac n) (energy_gap M) x).trans
      (add_le_add (flat_le M d j e x) le_rfl)) (r.2 x)

theorem compact_probe:Localized c (probe d n):=by
  intro x B b
  apply rellich d (fun i=>piece (vac n) (x i)) (2*B)
  intro i
  refine (projected_price d j (energy M) (energy_positive M) (x i) (vac n)).trans
    ((flat_le M d j e (x i)).trans ?_)
  have a:=b i
  rw [c.square] at a
  linarith only [principal_lower (rel M d j e s h r l) (x i),a,sq_nonneg ‖entrance d n (x i)‖]

end Lowest

end UV.WilsonForm
