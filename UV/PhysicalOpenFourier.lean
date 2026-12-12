import UV.PhysicalOpenSlots

/-! Open-line endpoint transform, including the zero-hop word. The extra
spatial entry is a zero displacement, with the bare spatial value divided
out. No Gaussian appears at that endpoint. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement
variable {M n : ℕ}

def endMask (σ : ℝ) (S : HoppingSpatialSlot) : ℂ :=
  S.positionDensity σ 0 / (twoBandDisplacementDensity σ 0:ℂ)

theorem endMask_value (σ : ℝ) (hσ : 0<σ) (S : HoppingSpatialSlot) :
    endMask σ S = if S.degree=0 then 1 else 0 := by
  have hp : 0 < twoBandDisplacementDensity σ 0 := by unfold twoBandDisplacementDensity; positivity
  have hn : (twoBandDisplacementDensity σ 0:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rcases S with ⟨k,u,b,p⟩
  cases k
  · simp [endMask,HoppingSpatialSlot.positionDensity,twoBandFourierLinkKernel,twoBand_link_variations_eval,
      twoBandDisplacementWave,hn]
  · simp [endMask,HoppingSpatialSlot.positionDensity,twoBandFourierLinkKernel,twoBand_link_variations_eval,
      twoBandLineMode]

abbrev EndData (n : ℕ) := (Fin (n+1) → ℝ) × (Fin n → Spatial)

def endSteps (x : EndData n) (j : Fin (n+1)) : OrderedHopStep :=
  (x.1 j, Fin.snoc (α := fun _ => Spatial) x.2 (0:Spatial) j)

def endPhase (p : ℝ × Spatial) (x : EndData n) :=
  orderedHopWave p.1 (∑ j, x.1 j) * orderedHopWave p.2 (∑ j, x.2 j)

def endDensity (a : Fin M → Fin (n+1)) (mk : Fin M → ElectricMark) (s : Bool)
    (m g σ : ℝ) (p : ℝ × Spatial) (x : EndData n) :=
  (g:ℂ)^n * endPhase p x / (twoBandDisplacementDensity σ 0:ℂ) *
    ∏ j, hoppingSlotDensity (straightSlot a mk s m j) σ (endSteps x j)

theorem endDensity_factor (a : Fin M → Fin (n+1)) (mk : Fin M → ElectricMark) (s : Bool)
    (m g σ : ℝ) (p : ℝ × Spatial) (x : EndData n) :
    endDensity a mk s m g σ p x =
      endMask σ (straightSlot a mk s m (Fin.last n)).2 *
        (terminalOpen a mk s m p).positionWord g σ x := by
  simp only [endDensity,endPhase,hoppingSlotDensity,endSteps,prod_mul_distrib,
    HoppingFourierOpen.positionWord,terminalOpen,endMask]
  rw [Fin.prod_univ_castSucc (fun j =>
    (straightSlot a mk s m j).2.positionDensity σ (Fin.snoc (α := fun _ => Spatial) x.2 (0:Spatial) j))]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  ring

def endSymbol (a : Fin M → Fin (n+1)) (mk : Fin M → ElectricMark) (s : Bool)
    (m g σ : ℝ) (p : ℝ × Spatial) : ℂ :=
  (straightPlacement a mk).coefficient * ∫ x, endDensity a mk s m g σ p x

theorem endSymbol_eq (a : Fin M → Fin (n+1)) (mk : Fin M → ElectricMark) (s : Bool)
    {m σ : ℝ} (hm : 0<m) (g : ℝ) (hσ : 0<σ) (p : ℝ × Spatial) :
    endSymbol a mk s m g σ p = (straightPlacement a mk).coefficient *
      (endMask σ (straightSlot a mk s m (Fin.last n)).2 * (terminalOpen a mk s m p).word g σ) := by
  have hv := terminalOpen_valid a mk s hm p le_rfl
  unfold endSymbol
  simp_rw [endDensity_factor]
  rw [integral_const_mul,((terminalOpen a mk s m p).position_transform hσ g
    (fun j => abs_pos.mp ((hv.1 j).symm ▸ hm))).2]

theorem endSymbol_norm (a : Fin M → Fin (n+1)) (mk : Fin M → ElectricMark) (s : Bool)
    {m σ : ℝ} (hm : 0<m) (g : ℝ) (hσ : 0<σ) (p : ℝ × Spatial) :
    ‖endSymbol a mk s m g σ p‖ ≤ ‖(terminalOpen a mk s m p).word g σ‖ := by
  rw [endSymbol_eq a mk s hm g hσ, norm_mul,(straightPlacement_cost _ _).2,one_mul,
      endMask_value σ hσ]
  split <;> simp

theorem endSymbol_measurable {Z : Type*} [MeasurableSpace Z] (a : Fin M → Fin (n+1))
    (mk : Fin M → Z → ElectricMark) (hmk : ∀ i, ElectricMark.borel (mk i))
    (s : Bool) (m g σ : ℝ) (p : Z → ℝ × Spatial) (hp : Measurable p) :
    Measurable (fun z => endSymbol a (mk · z) s m g σ (p z)) := by
  have hb := straightPlacement_borel a mk hmk
  let F := fun t : Z × EndData n => endDensity a (mk · t.1) s m g σ (p t.1) t.2
  have hF : Measurable F := by
    have hw : Measurable (fun x : Z × EndData n => (g:ℂ)^n * endPhase (p x.1) x.2 / (twoBandDisplacementDensity σ 0:ℂ)) := by
      unfold endPhase orderedHopWave
      fun_prop
    apply hw.mul
    apply measurable_prod
    intro j _
    have hx : Measurable (fun x : EndData n => endSteps x j) := by
      cases j using Fin.lastCases with
      | last => simp only [endSteps,Fin.snoc_last]; fun_prop
      | cast j => simp only [endSteps,Fin.snoc_castSucc]; fun_prop
    simp only [straightSlot,hopping_placed_density]
    exact ((hb.2 j).comp (measurable_fst.prodMk (hx.comp measurable_snd))).mul
      ((orderedHop_bare_measurable _ _).comp (hx.comp measurable_snd))
  exact hb.1.mul hF.stronglyMeasurable.integral_prod_right'.measurable

end UV.SectorPlane.OrderedTwoBandPath
