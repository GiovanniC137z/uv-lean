import UV.OpticalAngularVacuumFloor
import UV.OpticalEndpointShiftOrbits

/-! The momentum on a flat angular bundle is the real offset plus the actual Fourier integer. Removing the common floor leaves a nonnegative potential in every occupied configuration. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.AngularVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
open Decay FlightVacuum
variable (δ θ:ℝ) (l j:ℤ) {n:ℕ}

def frequency (A:Finset (Signed n)):=θ+(winding l j A:ℝ)
def Separated:Prop:=0≤δ ∧ ∀ z:ℤ,δ≤|θ+(j:ℝ)+(l:ℝ)*(z:ℝ)|

theorem separation (b:Separated δ θ l j) (A:Finset (Signed n)):
    δ^2≤frequency θ l j A^2:=by
  have t:=pow_le_pow_left₀ b.1 (b.2 (particles A)) 2
  rw [sq_abs] at t
  simpa only [frequency,winding,Int.cast_add,Int.cast_mul,add_assoc] using t

theorem fixed_gap (k:Gap.Sector):Separated 1 0 0 k.val:=by
  refine ⟨zero_le_one,fun z=>?_⟩
  simp only [zero_add,Int.cast_zero,zero_mul,add_zero]
  exact_mod_cast Int.one_le_abs k.property

theorem orbit_gap (D:BundleGap) (k:D.Sector):Separated D.lower D.offset D.jump k.val:=
  ⟨D.pos.le,k.property⟩

theorem through_zero:Separated 0 0 l j:=⟨le_rfl,fun _=>abs_nonneg _⟩

def excess (a:fibres n):=frequency θ l j a.1^2-δ^2

def remainder (n:ℕ):Form (Occupied n):=fun r x y=>
  ((1/r^8:ℝ):ℂ)*level (excess δ θ l j) x y

theorem remainder_reg (b:Separated δ θ l j) (n:ℕ):
    Regular (embed (fibres n)) (remainder δ θ l j n):=by
  let g:=fun r:ℝ=>1/r^8
  have a:Measurable g:=by unfold g;fun_prop
  have u:ContinuousOn g interval:=continuousOn_const.div (continuousOn_id.pow 8)
    (fun _ h=>(pow_pos h.1 _).ne')
  refine ⟨fun r=>(level_pair _).times (g r),fun x y=>a.complex_ofReal.mul measurable_const,?_,?_⟩
  · intro y K h k
    obtain ⟨A,w⟩:=h.exists_bound_of_continuousOn (u.mono k)
    let v:=weighted (excess δ θ l j) y
    refine ⟨max A 0*‖v‖,by positivity,fun x r hr=>?_⟩
    rw [remainder,norm_mul,Complex.norm_real,mul_assoc,mul_comm ‖v‖]
    exact mul_le_mul ((w r hr).trans (le_max_left ..)) (norm_inner_le_norm ..)
      (norm_nonneg _) (le_max_right ..)
  intro r _ x
  rw [remainder,Complex.re_ofReal_mul,level_diag]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _=>
    mul_nonneg (sub_nonneg.mpr (separation δ θ l j b i.1)) (sq_nonneg _))

theorem remainder_admissible (b:Separated δ θ l j) (n:ℕ):
    Admissible (Decay.entrance quartic n) (quartic.potential (remainder δ θ l j n)):=by
  have a:=remainder_reg δ θ l j b n
  have k:=quartic.potential_pair a.fibre
  have d (x:C (Occupied n)):0≤(quartic.potential (remainder δ θ l j n) x x).re:=by
    rw [quartic.potential_re a.fibre]
    exact integral_nonneg_of_ae (radial_ae.mono fun r h=>mul_nonneg (quartic.pos h).le (a.2.2.2 r h _))
  exact exhaust k d fun y=>⟨_,k,fun x=>⟨d x,le_rfl⟩,by linarith [d y],
    quartic.potential_column a.fibre a.2.2.1 y⟩

end UV.WilsonForm.AngularVacuum
