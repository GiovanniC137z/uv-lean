import UV.SoftTorusTracks

/-! Stability of a complete divided graph along two samplings of its
chord momenta. The transferred photon momenta may depend on the box. -/
noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane Asymptotics
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft
variable {h t : ℕ} {V : Type} [DecidableEq V]
variable (G : HeatSewing h t V (Fin 2)) {a m : ℝ}
abbrev Flow (h t : ℕ) := Fin h ⊕ Fin t → K

def externalSlots (v : V) : Finset (Fin (G.r v)) :=
  Finset.univ.filter fun i => (G.chart v i).isRight

theorem external_slots_weight (v : V) (q : Flow h t) (p : Fin 2 → K) :
    externalScale (G.externalSlots v) (G.momenta v q p) =
      ∏ x with G.ext x=v,w (p x) := by
  unfold externalScale externalSlots
  rw [Finset.prod_filter]
  have hh := (G.chart v).prod_comp (fun j => if j.isRight then w (G.incident v q p j) else 1)
  refine hh.trans ?_
  rw [Fintype.prod_sum_type]
  simp [incident]
  exact Finset.prod_attach _ (fun j => w (p j))

theorem momenta_limit (v : V) {q : ℕ → Flow h t} {b : Flow h t}
    (hq : Tendsto q atTop (𝓝 b)) {p : ℕ → Fin 2 → K} (hp : Tendsto p atTop (𝓝 0)) :
    Tendsto (fun n => G.momenta v (q n) (p n)) atTop (𝓝 (G.momenta v b 0)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [momenta,Function.comp_apply]
  rcases G.chart v i with (j|j)|j
  · exact tendsto_pi_nhds.mp hq j.val
  · exact (tendsto_pi_nhds.mp hq j.val).neg
  · exact tendsto_pi_nhds.mp hp j.val

variable [Fintype V]
def density (a m e : ℝ) (U : Tests h t (Fin 2)) (p : Fin 2 → K) (q : Flow h t) :=
  (∏ i,(barePhoton (U.left i) (U.right i) (q i) : ℂ)) *
    ∏ v,heatLogVertex a m e (G.polarizations U v) (G.momenta v q p)

private theorem bare_continuous (u v : UnitVector K) {p : K} (hp : p ≠ 0) :
    ContinuousAt (fun k => (barePhoton u v k : ℂ)) p := by
  simp only [barePhoton,wilsonTransverseEntry,Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton]
  fun_prop (disch := positivity)

theorem divided_graph_tracking (ha : 0<a) (hm : 0<m) (e : ℝ)
    (U : Tests h t (Fin 2)) (k : ℕ → K) (hk : Tendsto k atTop (𝓝 0))
    (q y : ℕ → Flow h t) (b : Flow h t)
    (hq : Tendsto q atTop (𝓝 b)) (hy : Tendsto y atTop (𝓝 b)) (hb : ∀ i,b i ≠ 0) :
    Tendsto (fun n => (G.density a m e U ![k n,-k n] (q n) -
      G.density a m e U ![k n,-k n] (y n)) / (‖k n‖^2:ℂ)) atTop (𝓝 0) := by
  let p := fun n => ![k n,-k n]
  have hp : Tendsto p atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact hk
    · simpa [p] using hk.neg
  let A := fun (z : ℕ → Flow h t) n v => heatLogVertex a m e (G.polarizations U v) (G.momenta v (z n) (p n))
  let B := fun (z : ℕ → Flow h t) n i => (barePhoton (U.left i) (U.right i) (z n i) : ℂ)
  let d := fun n v => ∏ j with G.ext j=v,w (p n j)
  have hA (v) : Tracks (d · v) (A q · v) (A y · v) := by
    have ht (n) (j) (hj : j∈G.externalSlots v) :
        G.momenta v (q n) (p n) j = G.momenta v (y n) (p n) j := by
      have hh := (Finset.mem_filter.mp hj).2
      simp only [momenta,Function.comp_apply]
      cases ht : G.chart v j with
      | inl x => simp [ht] at hh
      | inr x => rfl
    have H := tracks_vertex (G.positive v) ha hm e (G.externalSlots v)
      (fun _ => G.polarizations U v) _ _ _ (G.momenta_limit v hq hp) (G.momenta_limit v hy hp) ht
    simp only [external_slots_weight] at H
    exact H
  have hB (i) : Tracks (fun _ => 1) (B q · i) (B y · i) := by
    have hc := bare_continuous (U.left i) (U.right i) (hb i)
    exact tracks_limits (hc.tendsto.comp (tendsto_pi_nhds.mp hq i)) (hc.tendsto.comp (tendsto_pi_nhds.mp hy i))
  have hD := ((tracks_product (fun _ _ => 1) (B q) (B y) hB).mul
    (tracks_product d (A q) (A y) hA)).diff
  have hs (n) : ‖(∏ _i : Fin h ⊕ Fin t,(1:ℝ))*(∏ v,d n v)‖ ≤ ‖(‖k n‖^2:ℂ)‖ := by
    simp only [d,Finset.prod_fiberwise,Finset.prod_const_one,one_mul,Fin.prod_univ_two,p,
      Matrix.cons_val_zero,Matrix.cons_val_one,w,norm_neg,norm_pow,Complex.norm_real,norm_norm,←sq]
    rw [Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg (k n)))]
    exact pow_le_pow_left₀ (le_min zero_le_one (norm_nonneg _)) (min_le_right ..) _
  exact (hD.trans_le hs).tendsto_div_nhds_zero

end UV.HeatLinkMarks.HeatSewing
