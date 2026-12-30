import UV.ZeroBoxUniformAway
import UV.ZeroBoxUniformUnit
import UV.ZeroBoxUniformMoving

/-! The completed coefficient for a locally chosen transverse polarization at each retained external momentum. This also gives one approximation threshold on a compact subset of a nonexceptional chart. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

local instance pol_countable : SecondCountableTopology Pol :=
  inferInstanceAs (SecondCountableTopology ↥{x : Spatial | ‖x‖ = 1})

local instance pol_borel : BorelSpace Pol :=
  inferInstanceAs (BorelSpace ↥{x : Spatial | ‖x‖ = 1})

open Source
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
  (L : E → CTPhoton) {T : Type} [Fintype T] [DecidableEq T]
  {v a : ℝ} (g : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (M : GradedMatterModel ι)
  (D : (c : Option (Fin n)) → CornerData (chargeRole G L c (T:=T)))
  {J : Type} [Fintype J]
  {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
  {y : ((Observation J × (Fin n → V)) × Chart R) → T → V} (hy : Continuous y)
  {w : ((Observation J × (Fin n → V)) × Chart R) → ℂ} (hw : Amplitude M g a (transfer G R) w)
  (s : Sides) {t : Y → Fin n → V} (ht : Continuous t)
  (hu : ∀ z j, j ∉ G.marked → t z j = 0) (hn : ∀ z, G.Nonexceptional (t z))

variable {b : J → Spatial → Pol}

include hv ha hy hw

theorem source_local {p : J → V} (hp : ∀ j,point (p j) ≠ 0)
    (hc : ∀ j,ContinuousAt (b j) (point (p j))) (hb : ∀ j v,⟪v,(b j v).val⟫ = 0)
    {d : ℕ → ℝ} {q : ℕ → Fin n → V} {u : Fin n → V} (hd : MeshData G d q u)
    {k : ℕ → J → V} (hk : Tendsto k atTop (𝓝 p)) :
    (∀ j,⟪point (p j),((observe b p).2 j).val⟫ = 0) ∧
    (∀ᶠ i in atTop, ∀ j,point (k i j) ≠ 0 ∧
      ⟪point (k i j),((observe b (k i)).2 j).val⟫ = 0) ∧
    Tendsto (fun i => box G R L g M D a y w (d i) (observe b (k i)) (q i)) atTop
      (𝓝 (bulk G R L g M D a y w (observe b p) u)) := by
  refine ⟨read_transverse hb p,?_,source_fixed G R L g hv ha M D hd
    (observe_limit hc hk) hy hw⟩
  apply Filter.eventually_all.mpr
  intro j
  have ht : Tendsto (fun i => point (k i j)) atTop (𝓝 (point (p j))) :=
    spatial_continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hk j)
  exact (ht.eventually (eventually_ne_nhds (hp j))).mono fun i hi =>
    ⟨hi,read_transverse hb _ j⟩

include ht hu hn in
theorem source_polarized [CompactSpace Y] {p : Y → J → V} (hp : Continuous p)
    (hnz : ∀ z j,point (p z j) ≠ 0)
    (hc : ∀ z j,ContinuousAt (b j) (point (p z j))) (hb : ∀ j v,⟪v,(b j v).val⟫ = 0) :
    (∀ᶠ i in atTop, ∀ z j, point (sample (s.step i) (p z j)) ≠ 0 ∧
      ⟪point (sample (s.step i) (p z j)),((observe b (sample (s.step i) ∘ p z)).2 j).val⟫ = 0) ∧
    Continuous (fun z => bulk G R L g M D a y w (observe b (p z)) (t z)) ∧
    TendstoUniformly (fun i z => box G R L g M D a y w (s.step i)
      (observe b (sample (s.step i) ∘ p z)) (s.snap i (t z)))
      (fun z => bulk G R L g M D a y w (observe b (p z)) (t z)) atTop := by
  refine ⟨(away s hp hnz).mono (fun i hi z j => ⟨hi z j,hb j _⟩), ?_⟩
  apply source_compact G R L g hv ha M D hy hw s ht hu hn
  intro i hi z x hz
  apply observe_limit (hc x)
  have ht' := (hp.tendsto x).comp hz
  have hd : Tendsto (fun l => sample (s.step (i l)) ∘ p (z l) - p (z l)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => sample_norm _ (s.positive _))
      (by simpa using (s.shrink.comp hi).const_mul 4)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hd.add ht'

end UV.BoxLimit.Uniform
