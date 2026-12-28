import UV.ZeroKuboMarginal

/-! Real coordinates in the free Gaussian metric. The mixed estimate
will use the joint metric of the horizontal transverse block and
the instantaneous temporal block. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ}
def quad (u : Cube n) := ∑ i,u i^2
def probe (u x : Cube n) := ∑ i,u i*x i

theorem quad_nonneg (u : Cube n) : 0≤quad u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem probe_cont (u : Cube n) : Continuous (probe u) := by unfold probe;fun_prop
theorem quad_cont (n) : Continuous (quad (n:=n)) := by unfold quad;fun_prop

theorem quad_smul (u : Cube n) (s : ℝ) : quad (s • u)=s^2 * quad u := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem even_quad (x h : Cube n) :
    quad (x+h)+quad (x-h)=2*quad x+2*quad h := by
  simp only [quad,Finset.mul_sum,←Finset.sum_add_distrib,Pi.add_apply,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_diff (u x h : Cube n) : probe u (x+h)-probe u (x-h)=2*probe u h := by
  simp only [probe,Finset.mul_sum,←Finset.sum_sub_distrib,Pi.add_apply,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_scale (u : Cube n) (s : ℝ) : probe u (s • u)=s*quad u := by
  simp only [probe,quad,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quad_gap (x u : Cube n) (r : ℝ) :
    quad (x-r • u)=quad x-2*r*probe u x+r^2*quad u := by
  simp only [quad,probe,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

def freePrice (u : Cube n) (t a : ℝ) := t^2*quad u/a

theorem optimized (u h : Cube n) (t : ℝ) {a : ℝ} (ha : 0<a) :
    2*t*probe u h-a*quad h ≤ freePrice u t a := by
  have hn := quad_nonneg (h-(t/a) • u)
  rw [quad_gap] at hn
  have he : freePrice u t a-(2*t*probe u h-a*quad h)=
      a*(quad h-2*(t/a)*probe u h+(t/a)^2*quad u) := by
    unfold freePrice
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg ha.le hn)

theorem optimum (u : Cube n) (t : ℝ) {a : ℝ} (ha : 0<a) :
    2*t*probe u ((t/a) • u)-a*quad ((t/a) • u)=freePrice u t a := by
  rw [pair_scale,quad_smul,freePrice]
  field_simp
  ring

theorem wide_eq (x : Cube n) : wide x=Real.exp (-(1/4:ℝ)*quad x) := by
  rw [wide,quad,Finset.mul_sum,Real.exp_sum]
  rfl

end UV.SlabPhoton
