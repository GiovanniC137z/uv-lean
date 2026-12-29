import UV.PhotonLimitSewLimit

/-! Vacuum normalization on the two sides individually. The remaining factor is independent of how the probes were placed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
variable (S:Cell)

open Sew
def gain (u v:ℝ):ℝ:=exp (log (S.Z (width u v))-(log (S.Z u)+log (S.Z v))/2)
def adjusted (u v:ℝ) (A B:Face S):ℂ:=(S.gain u v:ℂ) *
    S.char (width u v) (A.diff B (splitTime u v))

theorem gain_symm (u v:ℝ):S.gain u v=S.gain v u:=by
  rw [gain,gain,width,width,add_comm u v,add_comm (log (S.Z u))]

theorem gain_self (u:ℝ):S.gain u u=1:=by
  rw [gain,width,add_self_div_two,add_self_div_two,sub_self,exp_zero]

theorem adjusted_eq (u v:ℝ) (A B:Face S):
    S.adjusted u v A B=(exp (-log (S.Z u)/2):ℂ)*conj (exp (-log (S.Z v)/2):ℂ)*
      S.paired u v A B:=by
  rw [adjusted,normalize,gain,exp_sub,exp_log (S.Z_pos _),Complex.conj_ofReal,
    ←Complex.ofReal_mul,←exp_add,show -log (S.Z u)/2+ -log (S.Z v)/2=
    -((log (S.Z u)+log (S.Z v))/2) by ring,exp_neg,Complex.ofReal_div,Complex.ofReal_inv,paired]
  have nz:(S.Z (width u v):ℂ)≠0:=by exact_mod_cast (S.Z_pos _).ne'
  field_simp

theorem bound_char (L:ℝ) (u:Input):‖S.char L u‖≤1:=by
  rw [char,Law.weyl]
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all _ fun _=>(Complex.norm_exp_ofReal_mul_I _).le)).trans (by simp)

theorem char_zero (L:ℝ):S.char L 0=1:=by
  rw [char,map_zero,Law.weyl]
  calc
    _ = ∫ _:(S.W L).law.Ω,(1:ℂ) ∂(S.W L).law.μ:=by
      apply integral_congr_ae
      filter_upwards with x
      simp [character]
    _ = _:=by simp

theorem empty (u v:ℝ):
    S.adjusted u v (Face.blank S) (Face.blank S)=(S.gain u v:ℂ):=by
  simp [adjusted,Face.diff,Face.blank,char_zero]

theorem unit (u:ℝ) (A:Face S):(S.adjusted u u A A).re≤1:=by
  rw [adjusted,gain_self,Complex.ofReal_one,one_mul]
  exact (Complex.re_le_norm _).trans (S.bound_char ..)

theorem adjusted_good {I:Type} [Fintype I] (u:I→ℝ) (b:∀ i,0≤u i) (F:I→Face S):
    Good (fun i j=>S.adjusted (u i) (u j) (F i) (F j)):=by
  simp_rw [adjusted_eq]
  exact (S.reflection u b F).mul _

end Cell
end UV.PhotonLimit
