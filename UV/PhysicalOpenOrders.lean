import UV.PhysicalOpenPackets

/-! Zero hops and finite endpoint sums. The coefficients may include
fermionic permutation signs, band projections and graph symmetry factors. -/

noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.OrderedTwoBandPath
open HoppingPlacement

theorem zero_hop_current {M : ℕ} (mk : Fin M → ElectricMark) (s : Bool)
    {m σ : ℝ} (hm : 0<m) (g : ℝ) (hσ : 0<σ) (p : ℝ × Spatial) :
    let a : Fin M → Fin 1 := fun _ => 0
    let R := straightSlot a mk s m 0
    endSymbol (n := 0) a mk s m g σ p =
      if R.2.degree=0 then (straightPlacement a mk).coefficient * R.1.value p.1 else 0 := by
  intro a R
  rw [endSymbol_eq a mk s hm g hσ,endMask_value σ hσ,HoppingFourierOpen.zero_hops]
  change _ * ((if R.2.degree=0 then 1 else 0) * R.1.value p.1) = _
  split <;> simp

theorem finite_order_sum {Y I B : Type*} [Fintype B] [MeasurableSpace Y]
    {D : I → Type*} [∀ N, Fintype (D N)] (μ : Measure Y) (w : B → ℂ)
    (F : B → (N : I) → D N → Y → ℂ) (h : ∀ b,
      (∀ N f, Integrable (F b N f) μ) ∧
      Summable (fun N => ∑ f : D N, ∫ y, ‖F b N f y‖ ∂μ)) :
    let G := fun N f y => ∑ b, w b * F b N f y
    (∀ N f, Integrable (G N f) μ) ∧
      Summable (fun N => ∑ f : D N, ∫ y, ‖G N f y‖ ∂μ) := by
  intro G
  have hI N f : Integrable (G N f) μ :=
    integrable_finset_sum _ (fun b _ => ((h b).1 N f).const_mul (w b))
  refine ⟨hI,?_⟩
  have hsum : Summable (fun N => ∑ b, ‖w b‖ * ∑ f : D N, ∫ y, ‖F b N f y‖ ∂μ) :=
    summable_sum (fun b _ => ((h b).2.mul_left ‖w b‖))
  apply hsum.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  intro N
  simp_rw [mul_sum]
  rw [sum_comm (f := fun b (f : D N) => ‖w b‖ * ∫ y, ‖F b N f y‖ ∂μ)]
  apply sum_le_sum
  intro f _
  have hi b (_ : b ∈ univ) := ((h b).1 N f).norm.const_mul ‖w b‖
  simp_rw [←integral_const_mul]
  rw [←integral_finset_sum _ hi]
  apply integral_mono (hI N f).norm (integrable_finset_sum _ hi)
  intro y
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)

/-- Finite sums over charged-band starts and endpoints, with arbitrary
fixed coefficients. In particular, use both starting bands once per
closed trace and select the prescribed band data on every open line. -/
theorem mixed_torus_packet_sum {V U J Z : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Fintype J]
    [MeasurableSpace Z] {n : ℕ} {d : V → ℕ} (c : V → Bool) (src dst : Fin n → Option (Fin n))
    (u v : J → Option (Fin n)) (b : Z → Fin n → OrderedTorusTransfer) (hb : Measurable b)
    (owner : ((w : V) × Fin (d w)) ≃ ((Fin n ⊕ J) × Bool) ⊕ U)
    (kind : Fin n ⊕ J → OrderedPhotonKind) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
    (ext : Z → U → ElectricMark) (he : ∀ i, ElectricMark.borel (ext · i))
    (C : ((V → Bool) × (V → Bool)) → ℂ) (p : Z → V → ℝ × Spatial) (hp : Measurable p)
    {δ : Fin 3 → ℝ} {h a m g σ : ℝ} (hh : 0<h) (hδ : ∀ i, h ≤ δ i)
    (ha : 0<a) (hg : 2*|g|<m) (hσ : 0<σ)
    (ρ : Measure Z) [SFinite ρ] (w : Z → ℂ) (hw : Integrable w ρ) :
    let μ := Measure.pi (fun _ : J => orderedTorusTransferMeasure)
    let ν := Measure.pi (fun i => hoppingFourierMeasure (c i))
    let G := fun (N : V → ℕ) (f : PathPositions c d N)
      (y : Z × (J → OrderedTorusTransfer) × ((i : V) → hoppingFourierSpace (c i))) =>
      ∑ l, C l * (w y.1 * pathGraph c src dst u v (b y.1) owner kind ij (ext y.1)
        l.1 l.2 (p y.1) δ a m g σ f y.2)
    (∀ N f, Integrable (G N f) (ρ.prod (μ.prod ν))) ∧ Summable
      (fun N : V → ℕ => ∑ f : PathPositions c d N, ∫ y, ‖G N f y‖ ∂ρ.prod (μ.prod ν)) := by
  intro μ ν G
  let F := fun (l : (V → Bool) × (V → Bool)) (N : V → ℕ) (f : PathPositions c d N)
      (y : Z × (J → OrderedTorusTransfer) × ((i : V) → hoppingFourierSpace (c i))) =>
    w y.1 * pathGraph c src dst u v (b y.1) owner kind ij (ext y.1) l.1 l.2 (p y.1) δ a m g σ f y.2
  exact finite_order_sum (ρ.prod (μ.prod ν)) C F
    (fun l => mixed_torus_packets c src dst u v b hb owner kind ij ext he l.1 l.2 p hp hh hδ ha hg hσ ρ w hw)

end UV.SectorPlane.OrderedTwoBandPath
