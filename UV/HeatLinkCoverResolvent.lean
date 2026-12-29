import UV.HeatLinkCoverDecay
import UV.HeatLinkCoverMatrix

/-! The magnetic resolvent estimate in operator norm on four-spin fibres. The displayed remainder is the kernel of the actual inverse for every real charge. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
open Periodic
local notation "μ₀" => (volume.prod (Measure.count : Measure (Fin 4)) : Measure SpinPoint)
local notation "H₀" => Lp ℂ 2 μ₀
variable {b : Frame} {a m v η : ℝ} {A : V → V}
variable (ha : 0<a) (e : ℝ) (hA : Continuous A)
variable (hp : LatticePeriodic b A) (hv : 0<v)

open scoped Matrix.Norms.L2Operator

def block (x y : V) : DiracMatrix := fun i j => L ha e hA hp hv (x,i) (y,j)

theorem block_cont : Continuous (fun z : V × V => block ha e hA hp hv z.1 z.2) := by
  exact continuous_matrix (fun i j => joint ha e hA hp hv i j)

theorem exponential (hm : 0 < m) (h : m ≤ v) (x y : V) :
    ‖block ha e hA hp (hm.trans_le h) x y‖ ≤
      (4*cost a m) * v⁻¹^2 * exp (-(rate a m)*‖x-y‖) := by
  rw [norm_sub_rev, mul_assoc 4, mul_assoc 4]
  exact spin_bound (mul_nonneg (mul_nonneg (cost_nn _ hm) (sq_nonneg _))
    (exp_pos _).le) (fun i j => entry ha e hA hp hm h (x,i) (y,j))

theorem magnetic (hm : 0 < m) (h : m ≤ v) :
    let U := R ha e hA hp (hm.trans_le h)
    let T := (hop ha e hA).op
    let D := block ha e hA hp (hm.trans_le h)
    0 < rate a m ∧ 0 ≤ 4*cost a m ∧
    (∀ f : H₀, massShift v T (U f) = f ∧ U (massShift v T f) = f) ∧
    ‖U‖ ≤ v⁻¹ ∧ Continuous (fun z : V × V => D z.1 z.2) ∧
    (∀ f : H₀, (∀ x : SpinPoint, Integrable
      (fun y : SpinPoint => D x.1 y.1 x.2 y.2*f y) μ₀) ∧
      ((U f : SpinPoint → ℂ) =ᵐ[μ₀] fun x =>
        v⁻¹ • f x + ∫ y : SpinPoint, D x.1 y.1 x.2 y.2*f y ∂μ₀)) ∧
    ∀ x y : V, ‖D x y‖ ≤ (4*cost a m)*v⁻¹^2*exp (-(rate a m)*‖x-y‖) := by
  let K := hop ha e hA
  have r := anti ha e hA hp
  have q := hm.trans_le h
  exact ⟨rate_pos _ hm,mul_nonneg (by norm_num) (cost_nn _ hm),
    fun f => ⟨K.inv_right r q f,K.inv_left r q f⟩,K.inv_size r q,block_cont ha e hA hp q,
    fun f => ⟨K.rest_int r q f,K.action r q f⟩,exponential ha e hA hp hm h⟩

end UV.SlabPhoton.Cover
