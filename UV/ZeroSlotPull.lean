import UV.ZeroSlotIntegral
import UV.ZeroRayApproach

/-! Changing an external momentum affects exactly one slot at its incident vertex and no other slot. The two external legs can occur at the same vertex. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open scoped Classical Topology Matrix.Norms.L2Operator
namespace UV.DoubleSoft

set_option maxHeartbeats 1400000

open UV.HeatLinkMarks.HeatSewing

variable {r n : ℕ} {C : ℝ} {f : Q r → ℂ}

def Slots (P : Q 2 → Q r) :=
  ∀ (j : Fin 2) (x : K), (∀ q,P (q+Pi.single j x)=P q) ∨
    ∃ i,∀ q,P (q+Pi.single j x)=P q+Pi.single i x

theorem Osc.pull (h : Osc n C f) (P : Q 2 → Q r) (hp : Slots P) :
    Osc n C (fun q => f (P q)) := by
  induction n generalizing f C with
  | zero => exact fun q => h _
  | succ n ih =>
    refine ⟨fun q => h.1 _,fun i x => ?_⟩
    change Osc n (C*‖x‖) (fun q => f (P (q+Pi.single i x))-f (P q))
    rcases hp i x with H|⟨j,H⟩
    · simp_rw [H,sub_self]
      exact (osc_const 2 n 0).mono (by rw [norm_zero];exact mul_nonneg h.nn (norm_nonneg _))
    · simp_rw [H]
      exact ih (h.2 j x)

variable {h t : ℕ} {V : Type} [DecidableEq V] (G : HeatSewing h t V (Fin 2))

theorem slot_law (v : V) (q : Flow h t) : Slots (G.momenta v q) := by
  intro j x
  by_cases e : G.ext j=v
  · let b : HeatSlots G.src G.dst G.ext v :=
      Sum.inr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    refine Or.inr ⟨(G.chart v).symm b,?_⟩
    intro p
    funext i
    by_cases hi : i = (G.chart v).symm b
    · subst i
      simp [momenta,b,incident]
    have hh : G.chart v i ≠ b := fun h => hi ((G.chart v).eq_symm_apply.mpr h)
    rw [Pi.add_apply,Pi.single_eq_of_ne hi,add_zero]
    simp only [momenta,Function.comp_apply]
    cases hq : G.chart v i with
    | inl k => rfl
    | inr k =>
      have hn : k.val ≠ j := by
        intro he
        apply hh
        rw [hq]
        exact congrArg Sum.inr (Subtype.ext he)
      simp [incident,Pi.single_eq_of_ne hn]
  · apply Or.inl
    intro p
    funext i
    simp only [momenta,Function.comp_apply]
    cases G.chart v i with
    | inl k => rfl
    | inr k =>
      have hn : k.val ≠ j := by
        intro he
        exact e (he ▸ (Finset.mem_filter.mp k.property).2)
      simp [incident,Pi.single_eq_of_ne hn]

variable [Fintype V] {a m : ℝ}

def raw (a m : ℝ) (U : Tests h t (Fin 2)) (q : Flow h t) (p : Q 2) :=
  ∏ v,(loopMatrix a m (G.polarizations U v) (G.momenta v q p)).trace

theorem raw_variation (ha : 0<a) (hm : 0<m) (U : Tests h t (Fin 2)) (q : Flow h t)
    (n : ℕ) : ∃ C,Osc n C (raw G a m U q) := by
  apply osc_product Finset.univ (fun v p =>
    (loopMatrix a m (G.polarizations U v) (G.momenta v q p)).trace)
  intro v
  obtain ⟨C,H⟩ := all_slots (G.positive v) ha hm n
  exact ⟨C,(H (G.polarizations U v)).pull _ (slot_law G v q)⟩

theorem raw_zero (ha : 0<a) (hm : 0<m) (U : Tests h t (Fin 2)) (q : Flow h t)
    (p : Q 2) (i : Fin 2) (hi : p i=0) : raw G a m U q p = 0 := by
  let v := G.ext i
  let b : HeatSlots G.src G.dst G.ext v :=
    Sum.inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  apply missing_leg (G.positive v) ha hm _ _ ((G.chart v).symm b)
  simp [momenta,b,incident,hi]

end UV.DoubleSoft