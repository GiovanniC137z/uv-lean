import UV.PhysicalOpenBound

/-! A charged component can be either an actual closed trace or the
directed path between two specified band endpoints. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

variable {M n : ℕ} {c : Bool}

abbrev EndAssignment (c : Bool) (M n : ℕ) := Fin M → Fin (n+if c then 2 else 1)

def pathComponent (c : Bool) (n : ℕ) (a : EndAssignment c M n) (mk : Fin M → ElectricMark)
    (s : Bool) (m : ℝ) (p : ℝ × Spatial) : HoppingFourierComponent c n :=
  let S := straightSlot a mk s m
  ⟨fun j => (S j).1,fun j => (S (Fin.castLE (by split <;> omega) j)).2,p⟩

theorem pathComponent_valid (a : EndAssignment c M n) (mk : Fin M → ElectricMark)
    (s : Bool) {m : ℝ} (hm : 0<m) (p : ℝ × Spatial) {K : ℕ} (hK : M ≤ K) :
    (pathComponent c n a mk s m p).valid m K := by
  cases c
  · exact terminalOpen_valid a mk s hm p hK
  · exact chargedLoop_valid (straightPlacement a mk) (sign := bandMass n s m)
      (fun _ => orderedHop_abs_signed_mass hm _) ((straightPlacement_cost _ _).1.le.trans hK)

def pathSymbol (c : Bool) (n : ℕ) (a : EndAssignment c M n) (mk : Fin M → ElectricMark)
    (s t : Bool) (m g σ : ℝ) (p : ℝ × Spatial) (δ : Fin 3 → ℝ) : hoppingFourierSpace c → ℂ :=
  match c,a with
  | true,a => fun k => evenLogFactor n * (straightPlacement a mk).coefficient *
      ((straightPlacement a mk).chargedLoop (bandMass n s m)).word g σ (k.1,orderedTorusMomentum δ k.2)
  | false,a => fun _ => if t=orderedHopBand s n then (-1:ℂ)^n * endSymbol a mk s m g σ p else 0

theorem pathSymbol_bound (a : EndAssignment c M n) (mk : Fin M → ElectricMark)
    (s t : Bool) {m σ : ℝ} (hm : 0<m) (g : ℝ) (hσ : 0<σ) (p : ℝ × Spatial)
    (δ : Fin 3 → ℝ) (x : hoppingFourierSpace c) :
    ‖pathSymbol c n a mk s t m g σ p δ x‖ ≤ ‖(pathComponent c n a mk s m p).word δ g σ x‖ := by
  cases c
  · simp only [pathSymbol]
    split
    · rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact endSymbol_norm a mk s hm g hσ p
    · simp
  · simp only [pathSymbol,norm_mul,(straightPlacement_cost _ _).2,mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (evenLogFactor_bound n)

theorem pathSymbol_measurable {Z : Type*} [MeasurableSpace Z] (a : EndAssignment c M n)
    (mk : Fin M → Z → ElectricMark) (hmk : ∀ i, ElectricMark.borel (mk i))
    (s t : Bool) {m σ : ℝ} (hm : 0<m) (g : ℝ) (hσ : 0<σ) (p : Z → ℝ × Spatial) (hp : Measurable p) (δ : Fin 3 → ℝ) :
    Measurable (fun z : Z × hoppingFourierSpace c => pathSymbol c n a (mk · z.1) s t m g σ (p z.1) δ z.2) := by
  cases c
  · simp only [pathSymbol]
    split
    · exact measurable_const.mul ((endSymbol_measurable a mk hmk s m g σ p hp).comp measurable_fst)
    · exact measurable_const
  · have hs j : bandMass n s m j ≠ 0 := abs_pos.mp
      ((orderedHop_abs_signed_mass hm (orderedHopBand s j)).symm ▸ hm)
    have h := measurable_charged _ (straightPlacement_borel a mk hmk) hs hσ g
    have hπ : Measurable (fun z : Z × ℝ × OrderedHopWinding => (z.1,z.2.1,orderedTorusMomentum δ z.2.2)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_of_countable (orderedTorusMomentum δ)).comp (measurable_snd.comp measurable_snd)))
    have hq := h.comp hπ
    simp only [Function.comp_def] at hq
    simp only [pathSymbol]
    exact (measurable_const.mul ((straightPlacement_borel a mk hmk).1.comp measurable_fst)).mul hq

variable {V : Type*} {d N : V → ℕ}

abbrev PathPositions (c : V → Bool) (d N : V → ℕ) :=
  (v : V) → EndAssignment (c v) (d v) (N v)

theorem pathComponent_labels {c : V → Bool} (f : PathPositions c d N) (s : V → Bool) (m : ℝ)
    (p : V → ℝ × Spatial) (mk : (v : V) → Fin (d v) → ElectricMark) :
    let L := fun v => pathComponent (c v) (N v) (f v) (mk v) (s v) m (p v)
    ∃ R : HoppingComponentMark L ≃ ScalarLabels mk,
      ∀ i, hoppingComponentFrequency L i = (mk (R i).1 (R i).2).frequency := by
  classical
  intro L
  have hc v := hopping_site_multiset_cover (fun i : {i // (mk v i).isScalar} => f v i)
    (fun i => (mk v i).frequency) (fun j => ((L v).time j).marks)
    (straightSlot_multiset (f v) (mk v) (s v) m)
  choose R hR using hc
  exact ⟨Equiv.sigmaCongrRight R,fun i => hR i.1 i.2⟩

end UV.SectorPlane.OrderedTwoBandPath
