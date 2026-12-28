import UV.OpticalEndpointSingletStream
import UV.OpticalEndpointGraphs

/-! All incidences of a neutral vertex share the same time and radius. At four ends the cost is exactly a constant times r^(−4/3) for the optical spinor, within the determinant budget. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
variable {X : Type} [MeasurableSpace X] {n : ℕ}

def bill (μ : ℝ) (k : ℕ) (r : ℝ) : ℂ :=
  ((M.normScalar μ*(M.pulse r)⁻¹:ℝ):ℂ)^k

theorem bill_m (μ : ℝ) (k : ℕ) : Measurable (M.bill μ k) :=
  (Complex.measurable_ofReal.comp (measurable_const.mul M.pulse_cont.measurable.inv)).pow_const _

theorem bill_power (μ : ℝ) (k : ℕ) {r : ℝ} (h : 0<r) :
    ‖M.bill μ k r‖=M.normScalar μ^k*r^(-(M.E.α/2*k)) := by
  have nn : 0≤M.normScalar μ:=sqrt_nonneg _
  rw [bill,norm_pow,Complex.norm_real,Real.norm_of_nonneg
    (mul_nonneg nn (inv_nonneg.mpr (M.pulse_pos h).le)),mul_pow,pulse,abs_of_pos h,
    ←rpow_neg h.le,←rpow_mul_natCast h.le,neg_mul]

theorem quartic_power (μ : ℝ) (e : M.E=Exponents.spinor) {r : ℝ} (h : 0<r) :
    ‖M.bill μ 4 r‖=M.normScalar μ^4*r^(-(4:ℝ)/3) := by
  rw [M.bill_power μ _ h,e]
  norm_num [Exponents.spinor]

theorem bill_cost (μ : ℝ) (e : M.E.b=1) {k : ℕ} (l : k≤4)
    (r : ℝ) (h : r∈Ioc (0:ℝ) 1) :
    ‖M.bill μ k r‖ ≤ M.normScalar μ^k*M.E.cost.V r := by
  have a : M.E.α/2*k ≤ M.E.detPower := by
    rw [Exponents.detPower,e]
    push_cast
    have m:=mul_le_mul_of_nonneg_left (show (k:ℝ)≤4 by exact_mod_cast l)
      (half_pos M.E.ha).le
    linarith [M.E.ha]
  rw [M.bill_power μ _ h.1]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans
    (M.E.dominates h.1 h.2 a)) (pow_nonneg (sqrt_nonneg _) _)

def scalarBundle {μ : ℝ} (h : 0<μ) (A : List (Fin n)) : Bundle n :=
  ⟨A,fun _=>.moving (M.movingScalar h) 0⟩

def quartic {μ : ℝ} (h : 0<μ) (A B : List (Fin n)) :=
  M.meeting (X:=X) (M.bill μ (A.length+B.length)) (M.scalarBundle h A) (M.scalarBundle h B)

theorem quartic_visit {μ : ℝ} (h : 0<μ) (e : M.E.b=1) (A B : List (Fin n))
    (l : A.length+B.length≤4) :
    M.Route X n false A B M.slab (M.quartic h A B) :=
  .neutral (M.bill_m μ _) (pow_nonneg (sqrt_nonneg _) _) (M.bill_cost μ e l)
    (M.scalarBundle h A) (M.scalarBundle h B)

theorem quartic_graph {μ : ℝ} (h : 0<μ) (e : M.E.b=1) (A B : List (Fin n))
    (l : A.length+B.length≤4) :
    M.Graph X n A B M.slab (fun q=>M.quartic h A B (q.1,q.2,0)) :=
  .probes (M.quartic_visit h e A B l) 0

end Model

end UV.OpticalMoment
