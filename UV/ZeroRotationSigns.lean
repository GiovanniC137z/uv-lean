import UV.ZeroRotationMass

/-! Both incidences of every internal photon are counted. Their frame signs from the matter vertices cancel the two signs from the transverse Maxwell tensor, including on a self-contraction. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

variable {h t : ℕ} {V : Type} [DecidableEq V] (G : HeatSewing h t V (Fin 2))

abbrev Edges (h t : ℕ) := Fin h ⊕ Fin t

structure TestChange (L : Motion) (U W : Tests h t (Fin 2)) (l r : Edges h t → ℝ)
    (s : Fin 2 → ℝ) : Prop where
  left : ∀ i,(W.left i).val=l i • L (U.left i).val
  right : ∀ i,(W.right i).val=r i • L (U.right i).val
  external : ∀ i,(W.external i).val=s i • L (U.external i).val
  square : ∀ i,(l i*r i)^2=1

def signAt (l r : Edges h t → ℝ) (s : Fin 2 → ℝ) (v : V) : Fin (G.r v) → ℝ :=
  (Sum.elim (Sum.elim (fun i : HeatFiber G.src v => l i.val)
    (fun i : HeatFiber G.dst v => r i.val)) (fun i : HeatFiber G.ext v => s i.val)) ∘ G.chart v

theorem sign_prod (l r : Edges h t → ℝ) (s : Fin 2 → ℝ) (v : V) :
    (∏ i,(signAt G l r s v i:ℂ)) =
      (∏ i with G.src i=v,(l i:ℂ)) * (∏ i with G.dst i=v,(r i:ℂ)) *
      ∏ j with G.ext j=v,(s j:ℂ) := by
  let a := Sum.elim (Sum.elim (fun i : HeatFiber G.src v => (l i.val:ℂ))
    (fun i : HeatFiber G.dst v => (r i.val:ℂ))) (fun i : HeatFiber G.ext v => (s i.val:ℂ))
  have hh := (G.chart v).prod_comp a
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at hh
  calc
    _ = ∏ i,a (G.chart v i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [signAt,Function.comp_apply]
      rcases G.chart v i with (j|j)|j <;> rfl
    _ = _ := by
      rw [hh]
      simp only [a,Sum.elim_inl,Sum.elim_inr]
      rw [Finset.prod_coe_sort _ (fun i => (l i:ℂ)),
        Finset.prod_coe_sort _ (fun i => (r i:ℂ)),
        Finset.prod_coe_sort _ (fun i => (s i:ℂ))]

variable {L : Motion} {U W : Tests h t (Fin 2)} {l r : Edges h t → ℝ}
  {s : Fin 2 → ℝ} {m a : ℝ}

theorem change_slot (hc : TestChange L U W l r s) (v : V) (i : Fin (G.r v)) :
    (G.polarizations W v i).val = signAt G l r s v i • L (G.polarizations U v i).val := by
  simp only [polarizations,signAt,Function.comp_apply]
  rcases G.chart v i with (j|j)|j
  · exact hc.left _
  · exact hc.right _
  · exact hc.external _

theorem change_transfer (L : Motion) (v : V) (q : Flow h t) (p : Q 2) :
    G.momenta v (L ∘ q) (L ∘ p) = L ∘ G.momenta v q p := by
  funext i
  simp only [momenta,Function.comp_apply]
  rcases G.chart v i with (j|j)|j
  · rfl
  · exact (map_neg L _).symm
  · rfl

variable [Fintype V]

theorem change_density (hc : TestChange L U W l r s) (hm : 0<m) (ha : 0<a)
    (e : ℝ) (p : Q 2) (q : Flow h t) :
    G.density a m e W (L ∘ p) (L ∘ q) =
      (∏ i,(s i:ℂ)) * G.density a m e U p q := by
  have hv (v : V) : heatLogVertex a m e (G.polarizations W v) (G.momenta v (L ∘ q) (L ∘ p)) =
      (∏ i,(signAt G l r s v i:ℂ)) * heatLogVertex a m e (G.polarizations U v) (G.momenta v q p) := by
    rw [change_transfer]
    exact heat_vertex hm ha e _ _ _ (change_slot G hc v) _
  have hb (i) : (barePhoton (W.left i) (W.right i) ((L ∘ q) i) : ℂ) =
      ((l i:ℂ) * (r i:ℂ)) * (barePhoton (U.left i) (U.right i) (q i) : ℂ) := by
    rw [Function.comp_apply,bare_rotate (hc.left i) (hc.right i),Complex.ofReal_mul,Complex.ofReal_mul]
  have hd : ((∏ i,(l i:ℂ)) * (∏ i,(r i:ℂ)))^2=1 := by
    rw [←Finset.prod_mul_distrib,←Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by
      rw [←Complex.ofReal_mul,←Complex.ofReal_pow,hc.square,Complex.ofReal_one]
  unfold HeatSewing.density
  simp only [hv,hb,sign_prod,Finset.prod_mul_distrib,Finset.prod_fiberwise]
  generalize (∏ i,(l i:ℂ)) = x at hd ⊢
  generalize (∏ i,(r i:ℂ)) = y at hd ⊢
  rw [show ∀ b c d : ℂ,x*y*b*(x*y*c*d) = (x*y)^2*(c*(b*d)) by intros; ring,hd,one_mul]

end UV.HeatRotation