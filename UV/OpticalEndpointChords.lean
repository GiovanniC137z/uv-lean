import UV.OpticalEndpointDilation
import UV.OpticalEndpointMask

/-! A translated Wilson symbol factors exactly as one optical pulse per transverse leg and a residual charged entry. Unit vectors may depend on the discrete momenta. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)

open UV.FixedShell
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [MeasurableSpace X] {n d : ℕ}

def residual (F : Spatial→E) (L : E→L[ℝ] ℂ) (r : ℝ) (u : Directions d) (x : Spatial) : ℂ :=
  L (M.loss r • mark F u (M.pulse r • x))

theorem residual_exact (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ) (r : ℝ) (u : Directions d) (x : Spatial) :
    L (mark (M.zoomSymbol F r) u x)=(M.pulse r:ℂ)^d*M.residual F L r u x := by
  rw [M.zoom_mark F h,mul_comm, mul_smul,map_smul,Complex.real_smul,Complex.ofReal_pow]
  rfl

theorem residual_bound (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ) {D : ℝ}
    (b : ∀ r (u : Directions d) x,‖mark (M.zoomSymbol F r) u x‖≤D*M.envelope r x*M.pulse r^d)
    {r : ℝ} (a : 0<r) (u : Directions d) (x : Spatial) :
    ‖M.residual F L r u x‖≤(‖L‖*D)*M.envelope r x := by
  have g:=(L.le_opNorm (mark (M.zoomSymbol F r) u x)).trans
    (mul_le_mul_of_nonneg_left (b r u x) (norm_nonneg _))
  rw [M.residual_exact F h,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (M.pulse_pos a).le,mul_comm] at g
  exact le_of_mul_le_mul_right (g.trans_eq (by ring)) (pow_pos (M.pulse_pos a) d)

theorem residual_cont (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ) (u : Directions d) :
    Continuous (fun q : ℝ × Spatial=>L (mark F u (M.pulse q.1 • q.2))) := by
  have f : ContDiff ℝ d F := h.of_le (by exact_mod_cast le_top)
  have c : Continuous (mark F u) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d=>Spatial) E
      (fun j=>(u j).val)).continuous.comp f.continuous_iteratedFDeriv'
  exact L.continuous.comp (c.comp ((M.pulse_cont.comp continuous_fst).smul continuous_snd))

theorem residual_m {Ω J : Type} [MeasurableSpace Ω] [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J] (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ) (u : J→Directions d) {r : Ω→ℝ} {x : Ω→Spatial} {i : Ω→J}
    (hr : Measurable r) (hx : Measurable x) (hi : Measurable i) :
    Measurable (fun q=>M.residual F L (r q) (u (i q)) (x q)) := by
  have c : Measurable (fun z : J × ℝ × Spatial=>L (mark F (u z.1) (M.pulse z.2.1 • z.2.2))) :=
    measurable_from_prod_countable_right fun j=>(M.residual_cont F h L (u j)).measurable
  have m : Measurable M.loss := (M.pulse_cont.measurable.inv).pow_const _
  simp only [residual,map_smul]
  let p : Ω→J×ℝ×Spatial := fun q=>(i q,r q,x q)
  have hp : Measurable p := hi.prodMk (hr.prodMk hx)
  let f := fun z : J × ℝ × Spatial=>L (mark F (u z.1) (M.pulse z.2.1 • z.2.2))
  change Measurable (fun q=>(M.loss ∘ r) q • (f ∘ p) q)
  exact (m.comp hr).smul (show Measurable (f ∘ p) from c.comp hp)

structure Vertex (X : Type) [MeasurableSpace X] (n : ℕ) where
  value : M.Point X ℝ n→ℂ
  m : Measurable value
  shift : M.Base X n→Spatial
  c : ℝ
  nn : 0≤c
  spatial : ∀ q : M.Base X n,∀ t∈Icc (0:ℝ) M.T,∀ k : Site,
    ‖value (q,t,k)‖≤c*M.envelope (q.1.val t) (M.momentum k+shift q)

def chord (F : Spatial→E) (L : E→L[ℝ] ℂ) (s : M.Base X n→Spatial)
    (u : M.Base X n→Directions d) (q : M.Point X ℝ n) : ℂ :=
  M.residual F L (q.1.1.val q.2.1) (u q.1) (M.momentum q.2.2+s q.1)

theorem vertex_rule {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    {i : M.Base X n→J} (hi : Measurable i) (u : J→Directions d)
    {s : M.Base X n→Spatial} (hs : Measurable s) (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ)
    (b : ∃ D : ℝ,0≤D ∧ ∀ r (w : Directions d) x,‖mark (M.zoomSymbol F r) w x‖≤D*M.envelope r x*M.pulse r^d) :
    ∃ H : M.Vertex X n,H.value=M.chord F L s (u ∘ i) := by
  obtain ⟨D,hD,g⟩:=b
  refine ⟨⟨M.chord F L s (u ∘ i),?_,s,‖L‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩,rfl⟩
  · unfold chord
    exact M.residual_m F h L u (r:=fun q : M.Point X ℝ n=>q.1.1.val q.2.1)
      (x:=fun q=>M.momentum q.2.2+s q.1) (i:=fun q=>i q.1)
      (M.eval_m measurable_fst.fst measurable_snd.fst)
      (((measurable_of_countable M.momentum).comp measurable_snd.snd).add (hs.comp measurable_fst))
      (hi.comp measurable_fst)
  · intro q t ht k
    exact M.residual_bound F h L g (q.1.property t ht) (u (i q)) (M.momentum k+s q)

end Model

end UV.OpticalMoment
