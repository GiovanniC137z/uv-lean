import UV.OpticalEndpointFormReference

/-! Exact coordinate evaluation of the radial and free occupation forms. Individual channel costs add as quadratic forms on the common radial core. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band
variable {I:Type} [DecidableEq I]


variable (d:Chart) (j:ℤ) (e:I→ℝ)
def flat (x y:C (FiniteVec I)):=d.diagonal (embed I) (angularPart d j (embed I)) x y+
  d.potential (fun _=>level e) x y

theorem flat_pair (u:∀ i,0≤e i):Pairing (flat d j e):=
  ((d.kinetic_form (embed I)).plus (d.potential_pair (ang_reg d j _).fibre)).plus
    (d.potential_pair (regular_level u).fibre)

theorem free_entry (i:I) (x:C ℂ) (y:C (FiniteVec I)) (r:ℝ):
    level e ((place i x).val r) (y.val r)=(e i:ℂ)*⟪wave scalar x r,wave scalar (piece i y) r⟫:=by
  change ⟪wave (embed I) (place i x) r,weighted e (y.val r)⟫=_
  rw [place_at,inner_smul_left,basis_pair,weighted_at,RCLike.inner_apply]
  change _=(e i:ℂ)*(y.val r i * conj (wave scalar x r))
  ring

theorem flat_entry (i:I) (x:C ℂ) (y:C (FiniteVec I)):
    flat d j e (place i x) y=bare d j x (piece i y)+(e i:ℂ)*⟪rad d x,rad d (piece i y)⟫:=by
  rw [flat,bare,Chart.diagonal,Chart.diagonal,slot_kinetic]
  congr 1
  · congr 1
    apply integral_congr_ae
    filter_upwards with r
    exact congrArg (fun z=>(d.f r:ℂ)*((angular d j r:ℂ)*z)) (slice_inner i x y r)
  rw [L2.inner_def,←integral_const_mul]
  apply integral_congr_ae
  unfold rad
  filter_upwards [radial_ae,d.lift_rep scalar x,d.lift_rep scalar (piece i y)] with r hr a b
  rw [a,b,Chart.insert,free_entry,Chart.field,Chart.field,←Complex.coe_smul,←Complex.coe_smul,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,←mul_assoc (↑√(d.f r):ℂ) (↑√(d.f r):ℂ),←Complex.ofReal_mul,
    Real.mul_self_sqrt (d.pos hr).le,mul_left_comm]

theorem flat_bill (u:∀ i,0≤e i) (x:C (FiniteVec I)) (s:Finset I)
    (p:∀ r,(x.val r).support⊆s):
    (flat d j e x x).re=
      ∑ i∈s,((bare d j (piece i x) (piece i x)).re+e i*‖read d i x‖^2):=by
  nth_rw 1 [resolve_test x s p]
  rw [finite_sum (flat_pair d j e u),Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [flat_entry,Complex.add_re,Complex.re_ofReal_mul,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

end Lowest

end UV.WilsonForm
