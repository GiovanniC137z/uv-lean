import UV.OpticalEndpointShiftOrbits
import UV.OpticalEndpointShiftChronology

/-! A hop multiplies the polar variable by the prescribed circle character. Cancelling its terminal factor against the outgoing mode leaves the real Brownian increment. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable {ι:Type} [Fintype ι]

theorem lift_character (l:ℤ) (q:M.History) (t:ℝ) :
    M.shift l q t=fourier l q.2.2*carrierPhase (l:ℝ) (M.liftAngle q t) := by
  rw [shift,angle,CircleClock.character,real_character,carrierPhase,Complex.ofReal_mul]

theorem final_character (l:ℤ) (q:M.History) (σ:ι→ℤ) (τ:ι→ℝ) :
    ∏ i,M.shift (l*σ i) q (τ i)=
    fourier (l*∑ i,σ i) q.2.2 * ∏ i,carrierPhase ((l:ℝ)*(σ i:ℝ)) (M.liftAngle q (τ i)) := by
  simp only [M.lift_character,Finset.prod_mul_distrib,Int.cast_mul]
  congr 1
  rw [Finset.mul_sum]
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,ih,fourier_add]

def slotCharge (j:ℝ) (l:ℤ) (σ:ι→ℤ) : Option ι→ℝ
  | none=>j
  | some i=>(l:ℝ)*(σ i:ℝ)
def slotTime (τ:ι→ℝ) : Option ι→ℝ
  | none=>0
  | some i=>τ i

theorem total_angular (D:BundleGap) (k:D.Sector) (σ:ι→ℤ) (τ:ι→ℝ)
    (t:ℝ) (ht:0≤t) :
    (∑ i,futureMark (slotCharge (D.freq k.val) D.jump σ i) (slotTime τ i) t)=
    D.freq k.val+(D.jump:ℝ)*(angularWordShift σ (fun i (_:Unit)=>τ i) () t:ℝ) := by
  rw [Fintype.sum_option]
  simp only [slotCharge,slotTime,futureMark,ht,if_true,angularWordShift,Int.cast_sum,Finset.mul_sum]
  apply congrArg (D.freq k.val+·)
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem ordered_marks (p:M.Path) (θ:Theta) (D:BundleGap) (k:D.Sector) (σ:ι→ℤ)
    (τ:ι→ℝ) (h:∀ i,τ i∈Icc (0:ℝ) M.T) :
    (∫ z,M.winding (D.freq k.val) (M.plant p z θ)*
        ∏ i,M.shift (D.jump*σ i) (M.plant p z θ) (τ i) ∂noise)=
    fourier (D.jump*∑ i,σ i) θ*
      (exp (-(∫ t,(D.freq k.val+(D.jump:ℝ)*(angularWordShift σ (fun i (_:Unit)=>τ i) () t:ℝ))^2*
        (p.val t)⁻¹^8 ∂M.slab)):ℂ) := by
  let a:=slotCharge (D.freq k.val) D.jump σ
  let s:=slotTime τ
  have u:∀ i,s i∈Icc (0:ℝ) M.T:=by
    intro i
    cases i with
    | none=>exact left_mem_Icc.mpr M.ht.le
    | some i=>exact h i
  have e:=M.chronological_character p θ a s u
  have b:(∫ t,(∑ i,futureMark (a i) (s i) t)^2*(p.val t)⁻¹^8 ∂M.slab)=
      ∫ t,(D.freq k.val+(D.jump:ℝ)*(angularWordShift σ (fun i (_:Unit)=>τ i) () t:ℝ))^2*
        (p.val t)⁻¹^8 ∂M.slab := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with t ht
    rw [show (∑ i,futureMark (a i) (s i) t)=_ from total_angular D k σ τ t ht.1.le]
  rw [←b,←e,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [M.final_character,Fintype.prod_option,winding,a,s,slotTime,slotCharge,plant]
  ring

end Model

end UV.OpticalMoment
