import UV.LocalNormalSpin

/-! The full ordered Dirac entry is uniformly tame after spatial weighting. The projection may mix spin indices and either time ordering may occur. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Spin
variable (A:Spin)

theorem left_tame {ι α:Type} [Fintype ι] {f:α→Sample ι→ℂ} (h:Tame f) (g:α→ℂ)
    {C:ℝ} (p:0≤C) (v:∀ y,‖g y‖≤C):
    Tame (fun y x=>g y*f y x):=(tame_const g p v).mul h

theorem times_tame {ι α:Type} [Fintype ι] {f:α→Sample ι→ℂ} (h:Tame f) (b:ℂ):
    Tame (fun y x=>b*f y x):=left_tame h _ (norm_nonneg _) (fun _=>le_rfl)

theorem line_tame {ι α:Type} [Fintype ι] {u:Sample ι→ℝ} (a:Window u)
    {m:ℝ} (p:0<m) (d:α→ℝ) (z:α→S):
    Tame (fun y x=>((1+‖z y‖)^4:ℝ)*A.line m (d y) (z y) (u x)):=by
  have v:=left_tame (Clock.plain.piece_tame Jet.scalar a p 4 d z)
    (fun y=>order (d y)*A.unit) (norm_nonneg A.unit) (fun y=>by
      rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (order_n _))
  have w:=times_tame (Clock.green.piece_tame Jet.scalar a p 4 d z) ((m:ℂ)*A.β)
  have e:=sum_tame Finset.univ _ (fun i=>times_tame
    (Clock.green.piece_tame (.partialD i) a p 4 d z) (Complex.I*A.α i))
  convert times_tame (plus_tame (plus_tame v w) e) (1/2:ℂ) using 1
  funext y x
  rw [line,mul_left_comm _ (1/2:ℂ),mul_add,mul_add,Finset.mul_sum]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  ring

end Spin
end UV.LocalNormal
