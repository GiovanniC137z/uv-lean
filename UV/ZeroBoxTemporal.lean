import UV.ZeroBoxCycle

/-! Sum the low temporal insertions at zero spatial momentum. The finite resolvent identity telescopes all carrier positions without moving a divergent trace. The zero-frequency case will follow by continuity. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (r : ℝ)
local notation "Mat" => Matrix ι ι ℂ

def advanceTime (ν : ℝ) (x : RootMomentum) := x+(ν,0)

def scalarBlock (m r ν : ℝ) (b : Block) (x : RootMomentum) :=
  H.inverse m r (advanceTime ν x+b.shift) * blockValue H m r b x

def scalarInsert (m r ν : ℝ) : List Block → RootMomentum → Mat
  | [],_ => 0
  | b::l,x => scalarBlock H m r ν b x * concatenate H m r l x +
      blockValue H m r b (advanceTime ν x) * scalarInsert m r ν l x

variable (ν : ℝ)
include hm

theorem divided (A : GradedHopping ι) (ω : ℝ) :
    (Complex.I*(ν:ℂ)) • (A.resolvent m (ω+ν) * A.resolvent m ω) =
      A.resolvent m ω - A.resolvent m (ω+ν) := by
  have he : A.symbol m (ω+ν)-A.symbol m ω = (Complex.I*(ν:ℂ)) • (1:Mat) := by
    simp only [GradedHopping.symbol,Complex.ofReal_add,mul_add,add_smul]
    abel
  calc
    _ = A.resolvent m (ω+ν) * (A.symbol m (ω+ν)-A.symbol m ω) * A.resolvent m ω := by
      rw [he,mul_smul_comm,mul_one,smul_mul_assoc]
    _ = _ := by
      rw [mul_sub,sub_mul,(A.resolvent_inverse hm (ω+ν)).2,one_mul,
        mul_assoc,(A.resolvent_inverse hm ω).1,mul_one]

theorem diagonal_step (b : Block) (x : RootMomentum) :
    (Complex.I*(ν:ℂ)) • scalarBlock H m r ν b x =
      blockValue H m r b x-blockValue H m r b (advanceTime ν x) := by
  have he : (Complex.I*(ν:ℂ)) •
      (H.inverse m r (advanceTime ν x+b.shift) * H.inverse m r (x+b.shift)) =
      H.inverse m r (x+b.shift) - H.inverse m r (advanceTime ν x+b.shift) := by
    simpa only [advanceTime,RootedHopping.inverse,Prod.fst_add,Prod.snd_add,add_zero,
      add_right_comm x.1 ν] using
      divided hm ν ((H.data (x.2+b.shift.2)).scale r) (x.1+b.shift.1)
  unfold scalarBlock blockValue
  rw [←mul_assoc,←smul_mul_assoc,he,sub_mul]
  simp only [advanceTime,Prod.snd_add,add_zero]

theorem scalar_telescope (l : List Block) (x : RootMomentum) :
    (Complex.I*(ν:ℂ)) • scalarInsert H m r ν l x =
      concatenate H m r l x-concatenate H m r l (advanceTime ν x) := by
  induction l with
  | nil => simp [scalarInsert,concatenate]
  | cons b l ih =>
    rw [scalarInsert,smul_add,←smul_mul_assoc,diagonal_step H hm r ν,←mul_smul_comm,ih]
    simp only [concatenate,List.map_cons,List.prod_cons,sub_mul,mul_sub]
    abel

variable [Nonempty ι]

theorem temporal_cancellation (hr : |r|≤1) (hn : ν≠0) (w : Cycle) :
    let f := fun z => (scalarInsert H m r ν w.pieces z).trace
    Integrable f ∧ (∫ z,f z)=0 := by
  intro f
  let g := fun z => (concatenate H m r w.pieces z).trace
  let a := Complex.I*(ν:ℂ)
  have ha : a≠0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hn)
  have he : f = fun z => a⁻¹ • (g z - g (z+(ν,0))) := by
    funext z
    have hs := congrArg Matrix.trace (scalar_telescope H hm r ν w.pieces z)
    rw [Matrix.trace_smul,Matrix.trace_sub] at hs
    change f z = a⁻¹ • (g z-g (advanceTime ν z))
    rw [←show a • f z=g z-g (advanceTime ν z) from hs,inv_smul_smul₀ ha]
  have hi : Integrable g := cycle_integrable H hm r hr w
  have hp : MeasurePreserving (fun z : RootMomentum => z+(ν,0)) volume volume :=
    (measurePreserving_add_right volume ν).prod (measurePreserving_add_right volume (0:Spatial))
  have hj : Integrable (fun z : RootMomentum => g (z+(ν,0))) := hp.integrable_comp_of_integrable hi
  have hu : (∫ z : RootMomentum,g (z+(ν,0)))=∫ z,g z :=
    hp.integral_comp (Homeomorph.addRight _).measurableEmbedding g
  rw [he]
  refine ⟨(hi.sub hj).smul a⁻¹,?_⟩
  rw [integral_smul,integral_sub hi hj,hu,sub_self,smul_zero]

end UV.BoxLimit