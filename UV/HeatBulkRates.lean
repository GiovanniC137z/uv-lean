import UV.HeatBulkGap
import UV.ZeroKuboAnchored

/-! Schur costs including both background differences of every inverse. All constants depend only on the envelope for the heat link and the mass. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Fluctuation
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω}
variable {c p q:ℝ}

open Matrix FiniteHop
variable {I:Type}
variable [Fintype I] {P K L U:Table I}
variable [DecidableEq I]


variable (D:Rates) (M:Mesh I)
def bundle:=reserveTable (dressed D M) (bare D M)
def allowance:=FiniteHop.single D + (FiniteHop.pair D +
    (FiniteHop.pair D*(D.b*D.H)*FiniteHop.single D+FiniteHop.single D*(D.b*D.H)*FiniteHop.pair D)+
    (FiniteHop.pair D*(D.b*D.H)*FiniteHop.single D+FiniteHop.single D*(D.b*D.H)*FiniteHop.pair D))
def totalRate:=bill (allowance D) (allowance D*(D.b*D.H)*allowance D)

omit [Fintype I] [DecidableEq I] in
theorem totalRate_nonneg:0≤totalRate D:=by
  have h₁:=reserve_pos D.b0 D.K0
  have h₂:=D.b0
  have h₃:=D.H0
  unfold totalRate bill allowance FiniteHop.pair FiniteHop.single
  positivity

theorem paid_bundle (hH:Row M (D.s/2) D.H):Paid M (D.s/2) (bundle D M) (allowance D):=by
  have d:=paid_dressed D M hH
  have k:=paid_bare D M hH
  have p:=paid_pair D M hH
  have s:=(half_pos D.s0).le
  have t:=(((p.mul k s).mul d s).add ((d.mul k s).mul p s))
  exact d.add ((p.add t).add t)

omit [Fintype I] [DecidableEq I] in
theorem tp:(bare D M)ᵀ=bare D M:=by
  ext i j
  simp only [bare,Matrix.transpose_apply,Matrix.smul_apply,shell_symm M 3 i j]

theorem tp_bundle:(bundle D M)ᵀ=bundle D M:=by
  have h:(dressed D M)ᵀ=dressed D M:=by ext i j;exact mirror_dressed D M i j
  simp only [bundle,reserveTable,limitTable,transpose_add,transpose_mul,h,tp,mul_assoc]

theorem bundle_ledger (hH:Row M (D.s/2) D.H)
    {Y:Type} [MeasurableSpace Y] {ν:Measure Y} {o:I} {Q:Y→Table I} {u:ℝ}
    (h:Budget ν M (D.s/2) o u Q):
    Integrable (fun y=>limitTable (bundle D M) (bare D M) (Q y) o o) ν ∧
    (∫ y,limitTable (bundle D M) (bare D M) (Q y) o o ∂ν)≤totalRate D*u*M.r o^2:=by
  have b:=paid_bundle D M hH
  have s:=(half_pos D.s0).le
  have t:(bundle D M*bare D M*bundle D M)ᵀ=bundle D M*bare D M*bundle D M:=by
    rw [transpose_mul,transpose_mul,tp_bundle,tp,mul_assoc]
  exact integrated_bound b (fun i j=>congrArg (fun S:Table I=>S i j) (tp_bundle D M))
    ((b.mul (paid_bare D M hH) s).mul b s) (fun i j=>congrArg (fun S:Table I=>S i j) t) h

end Fluctuation
end UV.HeatBulk
