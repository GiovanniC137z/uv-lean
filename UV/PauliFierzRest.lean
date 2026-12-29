import UV.PauliFierzMultiply
import UV.PauliFierzVacuum
import UV.PauliFierzGram

/-! Pointwise vacuum actions and the exact polarization cancellation on the full one-photon sector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
variable {f g:Wave}
theorem Test.ket_eq (h:Test f) (l:Test g) (e:f=g):h.ket=l.ket :=
  Subtype.ext (congrArg vec e)

theorem test_sum {ι:Type} {F:ι→Wave} (s:Finset ι) (h:∀ i,Test (F i)):
    Test (∑ i ∈ s,F i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using test_zero
  | @insert k s b ih=>rw [Finset.sum_insert b];exact (h k).add ih

theorem ket_sum {ι:Type} {F:ι→Wave} (s:Finset ι) (h:∀ i,Test (F i)):
    (test_sum s h).ket=∑ i ∈ s,(h i).ket:=by
  classical
  induction s using Finset.induction_on with
  | empty=>
    conv_rhs => rw [Finset.sum_empty,←test_ket_zero]
  | @insert k s b ih=>
    conv_rhs => rw [Finset.sum_insert b,←ih,←Test.ket_add]
    exact Test.ket_eq _ _ (Finset.sum_insert b)

theorem Smear.kills {u:Mode→ℝ} (p:Smear u):p.down.op v=0 := by
  rw [v,p.down.apply,←test_ket_zero]
  exact Test.ket_eq _ _ (ann_vac _)

theorem Symbol.kills {T:Config→ℝ} (p:Symbol T) (h:T []=0):p.action.op v=0 := by
  rw [v,p.action.apply,←test_ket_zero]
  apply Test.ket_eq
  funext x;cases x <;> simp [diag,vac,h]

theorem transverse_vec (d:Frame) (r s:ℝ) (k:Mode) :
    (∑ i,k.1 i*vector d r s i k)=0:=by
  have t:=d.transverse k
  rw [PiLp.inner_apply] at t
  simp only [RCLike.inner_apply,conj_trivial] at t
  convert congrArg (filterF r s (freq k)*·) t using 1
  · rw [Finset.mul_sum];exact Finset.sum_congr rfl fun i _=>by unfold vector;ring
  · rw [mul_zero]

theorem transverse_vac (d:Frame) {r s:ℝ} (a:0<r) (h:0≤s):
    (∑ i,(k_symbol i).action.op ((physical_smear d a h i).up.op v))=0:=by
  let F i:=diag (K i) (create (vector d r s i) vac)
  have w (i):Test (F i):=(vacuum.create (physical_smear d a h i)).diag (k_symbol i)
  have q (i):(k_symbol i).action.op ((physical_smear d a h i).up.op v)=(w i).ket:=by
    rw [v,DualAction.apply,DualAction.apply]
  simp_rw [q]
  rw [←ket_sum,←test_ket_zero]
  apply Test.ket_eq
  funext x
  cases x with
  | nil=>simp [F,diag,K,total]
  | cons k x=>
    rw [Finset.sum_apply]
    cases x with
    | cons z y=>simp [F,diag,create_vac,vac]
    | nil=>
      simpa [F,diag,create_vac,vac,K_cons,show ∀ i,K i []=0 from fun _=>rfl] using
        congrArg Complex.ofReal (transverse_vec d r s k)

end UV.PauliFierz
