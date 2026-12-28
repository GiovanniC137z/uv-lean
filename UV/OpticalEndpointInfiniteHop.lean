import UV.OpticalEndpointInfiniteDerivative

/-! Arbitrary unit-direction contacts, including the extra derivatives produced by rooting. The two physical symbols satisfy the spatial hypothesis at every derivative order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
open UV.FixedShell

def hop (F : Spatial→V) (L : V→L[ℝ] ℂ) (s : K.Base→Spatial) (u : K.Base→Directions d)
    (q : K.Point ℝ) :=
  L (mark (K.M.zoomSymbol F (q.1.1.val q.2.1)) (u q.1) (q.2.2+s q.1))

def paidHop (F : Spatial→V) (L : V→L[ℝ] ℂ) (s : K.Base→Spatial)
    (u : K.Base→Directions d) (c : ℕ) (q : K.Point ℝ) :=
  K.hop F L s u q / (K.M.share (K.M.slice n) (q.1.1.val q.2.1):ℂ)^c

theorem paid_hop_m (F : Spatial→V) (h : ContDiff ℝ ∞ F) (L : V→L[ℝ] ℂ)
    {s : K.Base→Spatial} (hs : Measurable s) {u : K.Base→Directions d} (hu : Measurable u)
    (c : ℕ) : Measurable (K.paidHop F L s u c) := by
  have r : Measurable (fun q : K.Point ℝ=>q.1.1.val q.2.1) :=
    K.M.eval_m measurable_fst.fst measurable_snd.fst
  exact (K.M.translated_mark_m F h L r (measurable_snd.snd.add (hs.comp measurable_fst))
    (hu.comp measurable_fst)).div ((Complex.measurable_ofReal.comp
      ((r.pow_const (K.M.slice n)).mul (K.M.pulse_cont.measurable.comp r))).pow_const c)

theorem hop_rule (F : Spatial→V) (h : ContDiff ℝ ∞ F) (L : V→L[ℝ] ℂ)
    {s : K.Base→Spatial} (hs : Measurable s) {u : K.Base→Directions d} (hu : Measurable u)
    {c : ℕ} (hc : c≤d) (hn : c≤2*n)
    (b : ∃ D : ℝ,0≤D ∧ ∀ r (w : Directions d) x,
      ‖mark (K.M.zoomSymbol F r) w x‖≤D*K.M.envelope r x*K.M.pulse r^d) :
    ∃ H : K.Vertex,H.value=K.paidHop F L s u c := by
  obtain ⟨D,j,f⟩:=b
  refine ⟨⟨_,K.paid_hop_m F h L hs hu c,s,‖L‖*D,mul_nonneg (norm_nonneg _) j,?_⟩,rfl⟩
  intro q hq t ht k
  let r:=q.1.val t
  let x:=k+s q
  have a : r∈Ioc (0:ℝ) 1:=K.M.inside_point hq ht
  have p:=K.M.share_pos a.1 (K.M.slice n)
  have e:=(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (f r (u q) x) (norm_nonneg _))
  unfold paidHop hop
  dsimp only
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le]
  refine (div_le_div_of_nonneg_right e (pow_nonneg p.le c)).trans ?_
  refine le_trans (b:=(‖L‖*D)*(K.M.pulse r^d/K.M.share (K.M.slice n) r^c*K.M.envelope r x))
    (le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (K.M.marked_power hc hn a)
    (K.M.envelope_nn _ _)) (mul_nonneg (norm_nonneg _) j)

end Fiber

end ContinuousLoop

end UV.OpticalMoment
