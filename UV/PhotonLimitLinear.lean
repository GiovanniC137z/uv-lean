import UV.ZeroKuboRemove
import UV.PhotonLimitExtract
import UV.PhotonLimitClamp

/-! Extraction for centered linear photon fields on separable normed test spaces. All affine coordinates use a common probability, and the comparison survives in quadratic form. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton TopologicalSpace
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D:ℕ→Law} {P:Law} {B:Type} [AddCommGroup B] [Module ℝ B] {C:Chart D P B}
  {u:∀ n,(D n).H} {x y:P.H} {δ:ℝ}


theorem Chart.Match.unique (a:C.Match u x) (b:C.Match u y):x=y:=by
  apply dist_eq_zero.mp
  exact tendsto_nhds_unique (a.distance b)
    (tendsto_const_nhds.congr fun _=>(dist_self _).symm)

def Maxwell (D:Law) (δ:ℝ) (f:E→D.H):Prop:=
  ∀ v,D.mean (f v)=0 ∧ Between δ (‖v‖^2) (‖f v‖^2)

def slope (δ:ℝ):=1/√(1-δ)
theorem slope_pos (e:δ<1):0<slope δ:=by have h:=sub_pos.mpr e;unfold slope;positivity
omit [NormedSpace ℝ E] in
theorem Maxwell.le {f:E→P.H} (h:Maxwell P δ f) (e:δ<1) (v:E):‖f v‖≤slope δ*‖v‖:=by
  have p:=slope_pos e
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤slope δ*‖v‖)).mp
  rw [mul_pow,slope,div_pow,Real.sq_sqrt (by linarith),one_pow,one_div,inv_mul_eq_div]
  exact (h v).2.2 e

theorem Maxwell.dist {f:E→ₗ[ℝ] P.H} (h:Maxwell P δ f) (e:δ<1) (v w:E):
    dist (f v) (f w)≤slope δ*dist v w:=by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact h.le e _

theorem linear_limit {f:∀ n,E→ₗ[ℝ] (D n).H} {g:E→P.H}
    (h:∀ n,Maxwell (D n) δ (f n)) (e:δ<1)
    (a:∀ v,C.Match (fun n=>f n v) (g v)):
    ∃ G:E→L[ℝ] P.H,(∀ v,C.Match (fun n=>f n v) (G v)) ∧ Maxwell P δ G:=by
  have t:Maxwell P δ g:=by
    intro v
    refine ⟨tendsto_nhds_unique (a v).tracks.avg (tendsto_const_nhds.congr
      (fun n=>(h n v).1.symm)),?_⟩
    exact between_limit tendsto_const_nhds ((a v).tracks.size.pow 2)
      (.of_forall fun n=>(h n v).2)
  let G:E→ₗ[ℝ] P.H:={
    toFun:=g
    map_add':=by
      intro v w
      apply (a (v+w)).unique
      simp only [map_add]
      exact (a v).add (a w)
    map_smul':=by
      intro c v
      apply (a (c • v)).unique
      simp only [map_smul,RingHom.id_apply]
      exact (a v).smul c}
  exact ⟨G.mkContinuous (slope δ) (t.le e),a,t⟩


end UV.PhotonLimit
