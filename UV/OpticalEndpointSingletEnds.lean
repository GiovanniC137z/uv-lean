import UV.OpticalEndpointSingletQuartic

/-! Exact cancellation of the auxiliary normalizations on both sides of a quartic vertex. Either orientation can use the same photon index and the same time. -/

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
variable {μ : ℝ} {n : ℕ} {X : Type} [MeasurableSpace X]

def scalarRead (μ : ℝ) (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) :=
  (wall z.2:ℂ)*(if e then conj (M.freeScalar μ (p.val t) t z.1) else M.freeScalar μ (p.val t) t z.1)

theorem scaled_end (h : 0<μ) (e : Bool) (p : M.Path) (t : ℝ) (z : Beam) :
    (M.normScalar μ:ℂ)*M.beamEnd e p t z (.moving (M.movingScalar h) 0)=
      (M.pulse (p.val t):ℂ)*M.scalarRead μ e p t z := by
  have x:=M.scalar_restore h (p.val t) t z.1
  cases e
  · simp only [beamEnd,face,vertical,ratioAt,tip,packed,Bool.false_eq_true,if_false,
      pow_zero,Complex.ofReal_one,one_mul,scalarRead]
    rw [mul_left_comm,x,mul_left_comm]
  · have y:=congrArg (fun v : ℂ=>conj v) x
    simp only [map_mul,Complex.conj_ofReal] at y
    simp only [beamEnd,face,vertical,ratioAt,tip,packed,if_true,pow_zero,
      Complex.ofReal_one,one_mul,scalarRead]
    rw [mul_left_comm,y,mul_left_comm]

theorem pay_one_mark (h : 0<μ) (e : Bool) (p : M.Path) {t : ℝ} (ht : t∈Icc 0 M.T)
    (z : Beam) :
    ((M.normScalar μ*(M.pulse (p.val t))⁻¹:ℝ):ℂ)*M.beamEnd e p t z (.moving (M.movingScalar h) 0)=
      M.scalarRead μ e p t z := by
  have v := Complex.ofReal_ne_zero.mpr (M.pulse_pos (p.property t ht)).ne'
  rw [Complex.ofReal_mul,Complex.ofReal_inv,mul_comm (M.normScalar μ:ℂ),mul_assoc,M.scaled_end h,
    inv_mul_cancel_left₀ v]

def scalarList (μ : ℝ) (e : Bool) (A : List (Fin n)) (p : M.Path) (t : ℝ) (z : Modes4 n) :=
  (A.map fun i=>M.scalarRead μ e p t (z i)).prod

theorem pay_all_marks (h : 0<μ) (e : Bool) (A : List (Fin n)) (p : M.Path)
    {t : ℝ} (ht : t∈Icc 0 M.T) (z : Modes4 n) :
    M.bill μ A.length (p.val t)*M.tips e (M.scalarBundle h A) p t z=M.scalarList μ e A p t z := by
  simp only [bill,tips,scalarBundle,scalarList]
  induction A with
  | nil=>simp
  | cons i A ih=>
    rw [List.length_cons,pow_succ',List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      mul_mul_mul_comm,M.pay_one_mark h e p ht,ih]

omit [MeasurableSpace X] in
theorem bare_quartic (h : 0<μ) (A B : List (Fin n)) (q : M.Point X ℝ n)
    (ht : q.2.1∈Icc 0 M.T) :
    M.quartic h A B q=
      M.scalarList μ false A q.1.1 q.2.1 q.1.2.2*M.scalarList μ true B q.1.1 q.2.1 q.1.2.2 := by
  rw [quartic,meeting,←M.pay_all_marks h false _ _ ht,←M.pay_all_marks h true _ _ ht]
  simp only [bill,pow_add]
  rw [mul_mul_mul_comm]

end Model

end UV.OpticalMoment
