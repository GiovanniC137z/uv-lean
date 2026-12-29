import UV.PauliFierzMoments

/-! The exact heat semigroup from the inverse energy calculus. Its value at time zero is the identity including on the edge of the inverse spectrum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
open UV.SeamResummed
variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)
variable (p:A.IsPositive)

open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation
def ht (t:ℝ):ℝ→ℝ:=if 0<t then inverseHeat t else 1

theorem ht_cont (t:ℝ):Continuous (ht t):=by
  unfold ht;split
  · exact (UV.SeamResummed.heat_diff _).continuous
  · exact continuous_const

theorem ht_pos {q t:ℝ} (b:0≤t) (r:0<q):ht t q=exp (-t*q⁻¹):=by
  rcases b.eq_or_lt with rfl|s
  · simp [ht]
  simp only [ht,if_pos s,inverseHeat_positive_energy r s,div_eq_mul_inv]

theorem ht_one {q:ℝ} (t:ℝ) (r:0≤q):‖ht t q‖≤1:=by
  by_cases b:0<t
  · rcases r.eq_or_lt with rfl|s
    · simp [ht,b,inverseHeat]
    rw [ht_pos b.le s,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (by rw [neg_mul];exact neg_nonpos.mpr (by positivity))
  · simp [ht,b]

def heat (A:X →L[ℂ] X) (t:ℝ) := cfc (ht t) A

include a in
theorem heat_zero :heat A 0=1:=by
  rw [heat,ht,if_neg (lt_irrefl _),cfc_one ℝ A a]

theorem heat_sa (A:X →L[ℂ] X) (t:ℝ):IsSelfAdjoint (heat A t) := IsSelfAdjoint.cfc

include p
theorem sp_nn {q:ℝ} (h:q∈spectrum ℝ A):0≤q:=
  spectrum_nonneg_of_nonneg ((nonneg_iff_isPositive _).mpr p) h

theorem heat_norm (t:ℝ):‖heat A t‖≤1:=norm_cfc_le zero_le_one fun _ h=>ht_one t (sp_nn p h)

theorem heat_contract (t:ℝ):‖heat A t u‖≤‖u‖:=
  ((heat A t).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (heat_norm p t))

theorem law_heat (hd:DenseRange A) {t:ℝ} (h:0≤t):
    Integrable (fun q=>exp (-t*q)) (energyLaw a u) ∧
    (∫ q,exp (-t*q) ∂energyLaw a u)=⟪A u,heat A t (A u)⟫.re:=
  law_test a u hd (by fun_prop) (ht_cont t) fun _ l m=>
    (ht_pos h ((sp_nn p l).lt_of_ne m.symm)).symm

theorem heat_add {t s:ℝ} (h:0≤t) (k:0≤s):
    heat A (s+t)=heat A s*heat A t:=by
  unfold heat
  rw [←cfc_mul _ _ A (ht_cont s).continuousOn (ht_cont t).continuousOn]
  apply cfc_congr
  intro q hq
  rcases (sp_nn p hq).eq_or_lt with rfl|b
  · rcases k.eq_or_lt with rfl|w
    · simp [ht]
    · simp [ht,w,add_pos_of_pos_of_nonneg w h,inverseHeat]
  dsimp only
  rw [ht_pos (add_nonneg k h) b,ht_pos h b,ht_pos k b,←exp_add];ring_nf

end UV.PauliFierz.Spectral
