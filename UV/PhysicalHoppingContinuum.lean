import UV.PhysicalHoppingAssembly

/-! Joint continuum estimate instantiated with the actual signed two-band
terms. Only the primitive electric labels carry routing data. No regularity,
degree or pulse-position hypotheses on manufactured loop slots are needed. -/
noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

variable {V : Type*} {d N : V → ℕ}

abbrev Fractions (d : V → ℕ) := (v : V) → Fin (d v) → ℝ × ℝ

/-- Extend the square parameter outside the integration domain so that its
linear factors stay bounded by one. This changes no integral. -/
def boundedFraction (x : ℝ × ℝ) := (min 1 (max 0 x.1),x.2)

theorem boundedFraction_mem (x : ℝ × ℝ) : (boundedFraction x).1 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem boundedFraction_ae [Fintype V] (d : V → ℕ) :
    ∀ᵐ r ∂Measure.pi (fun v => hoppingInterpolationCube (d v)), ∀ v i,
      boundedFraction (r v i) = r v i := by
  apply ae_all_iff.mpr
  intro v
  filter_upwards [(Measure.quasiMeasurePreserving_eval (fun w => hoppingInterpolationCube (d w)) v).ae
    (in_interpolation_cube (d v))] with r hr
  intro i
  exact Prod.ext (by simp only [boundedFraction,max_eq_right (hr i).1,min_eq_right (hr i).2]) rfl

theorem ElectricMark.borel_comp {Z Q : Type*} [MeasurableSpace Z] [MeasurableSpace Q]
    {mk : Q → ElectricMark} (h : ElectricMark.borel mk) {q : Z → Q} (hq : Measurable q) :
    ElectricMark.borel (fun z => mk (q z)) := by
  refine ⟨h.1.comp hq,h.2.1.comp hq,?_⟩
  rcases h.2.2 with h'|⟨e,he,h'⟩
  · exact Or.inl fun _ => h' _
  · exact Or.inr ⟨e ∘ q,he.comp hq,fun _ => h' _⟩

variable {Q : Type*} [MeasurableSpace Q]

def routedPlacement (f : Positions d N) (mk : (v : V) → Fin (d v) → Q → ElectricMark)
    (v : V) (z : Fractions d × Q) :=
  placementAt f v (mk v · z.2) (fun i => boundedFraction (z.1 v i))

theorem routedPlacement_borel (f : Positions d N) (mk : (v : V) → Fin (d v) → Q → ElectricMark)
    (hmk : ∀ v i, ElectricMark.borel (mk v i)) (v : V) :
    borelFamily (routedPlacement f mk v) := by
  apply combined_borel (fun i (z : Fractions d × Q) => mk v i z.2)
    (fun i => ElectricMark.borel_comp (hmk v i) measurable_snd) (positionsAt f v) (fun i => (f v i).2)
    (r := fun i z => boundedFraction (z.1 v i))
  intro i
  exact (show Measurable boundedFraction by unfold boundedFraction; fun_prop).comp
    ((measurable_pi_apply i).comp ((measurable_pi_apply v).comp measurable_fst))

def routedLoop (f : Positions d N) (mk : (v : V) → Fin (d v) → Q → ElectricMark)
    (s : V → Bool) (m : ℝ) (v : V) (z : Fractions d × Q) :=
  (routedPlacement f mk v z).chargedLoop (bandMass (N v) (s v) m)

variable [Fintype V] [DecidableEq V] {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X]
    {n : ℕ} {A : E → Fin n → ℝ}

def placedGraph (B : WilsonIncidenceBasis A)
    (kind : E → OrderedPhotonKind) (ij : E → Fin 3 × Fin 3) (b : Fin n → OSFourSpace)
    (mk : (v : V) → Fin (d v) → (B.Chord → OSFourSpace) → ElectricMark)
    (s : V → Bool) (a m g σ : ℝ) (f : Positions d N)
    (y : (B.Chord → OSFourSpace) × (V → ℝ × Spatial)) : ℂ :=
  ∫ r : Fractions d, (∏ v, (routedPlacement f mk v (r,y.1)).coefficient) *
    hoppingFourierGraph B kind ij b a g σ (fun v q => routedLoop f mk s m v (r,q)) y
    ∂Measure.pi (fun v => hoppingInterpolationCube (d v))

/-- The signed integrated placements of each fixed band assignment are
absolutely summable. The equality of labels below just pairs the original
density probes of the graph with their signed scalar photon ends and any
exterior probes. It is independent of all hop counts, slot choices, and
subtraction parameters. -/
theorem placedGraph_absolute (B : WilsonIncidenceBasis A)
    (kind : E → OrderedPhotonKind) (ij : E → Fin 3 × Fin 3) (b : Fin n → OSFourSpace)
    (mk : (v : V) → Fin (d v) → (B.Chord → OSFourSpace) → ElectricMark)
    (hmk : ∀ v i, ElectricMark.borel (mk v i))
    (ends : ∀ q, ScalarLabels (fun v => (mk v · q)) ≃ HoppingScalarEnd kind ⊕ X)
    (he : ∀ q (e : HoppingScalarEnd kind), let i := (ends q).symm (.inl e)
      (mk i.1 i.2 q).frequency = hoppingScalarFrequency kind (B.flow b q) e)
    (s : V → Bool) {a m g σ : ℝ} (ha : 0<a) (hg : 2*|g|<m) (hσ : 0<σ) :
    let G := fun (N : V → ℕ) (f : Positions d N) => placedGraph B kind ij b mk s a m g σ f
    (∀ N f, Integrable (G N f)) ∧
      Summable (fun N : V → ℕ => ∑ f : Positions d N, ∫ y, ‖G N f y‖) := by
  intro G
  let P := B.Chord → OSFourSpace
  let Y := P × (V → ℝ × Spatial)
  let M := ∑ v, 2*d v
  have hM v : 2*d v ≤ M := single_le_sum (f := fun v => 2*d v) (fun _ _ => Nat.zero_le _) (mem_univ v)
  have hm : 0<m := by linarith [abs_nonneg g]
  have hcost (N : V → ℕ) (f : Positions d N) : Integrable (G N f) ∧
      (∫ y, ‖G N f y‖) ≤ (∏ c : B.Chord, ∫ p, (kind c).envelope a p) *
        ∏ v, hoppingFourierBudget m g hσ M * (|g|/m)^(N v) := by
    let L := routedLoop f mk s m
    have hv v (z : Fractions d × P) := placedBand_valid f v (s v) hm (mk v · z.2)
      (fun i => boundedFraction (z.1 v i)) (fun _ => boundedFraction_mem _) (hM v)
    have hs v j : bandMass (N v) (s v) m j ≠ 0 := abs_pos.mp
      ((orderedHop_abs_signed_mass hm (orderedHopBand (s v) j)).symm ▸ hm)
    have hR (z : Fractions d × P) := placedBand_labels f s m (fun v => (mk v · z.2))
      (fun v i => boundedFraction (z.1 v i))
    choose R hR' using hR
    let β (z : Fractions d × Y) := ∏ v, (routedPlacement f mk v (z.1,z.2.1)).coefficient
    apply hopping_fourier_graph_fractions B kind ij b ha hm hσ M
      (Measure.pi (fun v => hoppingInterpolationCube (d v))) L (fun v z => (hv v z).1)
      (fun v => measurable_charged _ (routedPlacement_borel f mk hmk v) (hs v) hσ g)
      (fun z => (R z).trans (ends z.2)) _ β
    · exact measurable_prod _ fun v _ => (routedPlacement_borel f mk hmk v).1.comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · intro z
      rw [show β z = _ from rfl,norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) (fun v _ => (hv v (z.1,z.2.1)).2)
    · intro z e
      let i := (ends z.2).symm (.inl e)
      have h := hR' z ((R z).symm i)
      rw [Equiv.apply_symm_apply] at h
      exact h.trans (he z.2 e)
  exact ⟨fun N f => (hcost N f).1,positions_summable d (div_nonneg (abs_nonneg g) hm.le)
    ((div_lt_one hm).mpr (by linarith [abs_nonneg g])) (hopping_fourier_budget_nonneg hm g hσ M)
    _ _ (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (fun N f => (hcost N f).2)⟩

end UV.SectorPlane.OrderedTwoBandPath
