import UV.PhotonLimitRecord
import UV.PhotonLimitRecover

/-! Encode countably many probes at every finite amplitude. The compact product uses the usual Borel sigma algebra. No points at infinity are introduced into the photon variables. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


def quota (n:ℕ):ℝ:=n+1

def Tail (D:Law) (x:D.H) (b:ℝ):Prop:=
  ∀ t:ℕ,∃ f:D.Ω→Icc (-quota t) (quota t),∃ m:Measurable f,
    dist x (read D m ⟨_,continuous_subtype_val⟩)≤b/quota t

abbrev Tape:= (j:ℕ × ℕ)→Icc (-quota j.2) (quota j.2)

def channel (i t:ℕ):C(Tape,ℝ):=⟨fun k=>(k (i,t)).val,continuous_subtype_val.comp
  (continuous_apply _)⟩

theorem record_tape (D:Law) (u:ℕ→D.H) (b:ℕ→ℝ) (h:∀ i,Tail D (u i) (b i)):
    ∃ k:D.Ω→Tape,∃ m:Measurable k,∀ i t,dist (u i) (read D m (channel i t))≤b i/quota t:=by
  choose f m h using h
  let k:D.Ω→Tape:=fun w j=>f j.1 j.2 w
  have a:Measurable k:=measurable_pi_lambda _ fun j=>m j.1 j.2
  refine ⟨k,a,fun i t=>?_⟩
  have e:read D a (channel i t)=read D (m i t) ⟨_,continuous_subtype_val⟩:=by
    apply Lp.ext
    exact (reads D a _).trans (reads D (m i t) ⟨_,continuous_subtype_val⟩).symm
  rw [e];exact h i t

theorem tail_of_record {P:Law} {j:P.Ω→Tape} (p:Measurable j) {x:P.H} (i:ℕ) {b:ℝ}
    (h:∀ t,dist x (read P p (channel i t))≤b/quota t):Tail P x b:=by
  intro t
  have m:Measurable (fun w=>j w (i,t)):=(measurable_pi_apply _).comp p
  refine ⟨_,m,?_⟩
  have e:read P m ⟨_,continuous_subtype_val⟩=read P p (channel i t):=by
    apply Lp.ext
    exact (reads P m _).trans (reads P p (channel i t)).symm
  rw [e];exact h t

theorem vanish (b:ℝ):Tendsto (fun i=>b/quota i) atTop (𝓝 0):=by
  simpa [quota,div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b


end UV.PhotonLimit
