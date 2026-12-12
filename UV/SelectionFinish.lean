import UV.SelectionFinishMarginal
import UV.SeamWeightedJet

/-! Two positive angular metrics with common one-leg energies,
and the one-hop electric jets of their diagonal-neutral pair sectors. -/
noncomputable section
namespace UV.SeamAngular
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.OpticalPairVolume
open UV.OpticalCurrentCone UV.SeamResummed UV.NeutralTipPair UV.NeutralTipCharge UV.NeutralTipMaxwell
open MeasureTheory Real Set Filter
open scoped Topology

/-- The M₁ preparation, with terminal ratio f = vq/v₀ and the
angular energy integrated only after the mark. -/
def singularPairLaw {T : ℝ} (hT : 0<T) (m κ : ℝ) (q : ℤ) (f : ℝ→ℝ) :=
  (neutralContinuousHopLaw m κ hT).withDensity fun p =>
    ENNReal.ofReal (markedPairDensity (selectionSlabWeight (singularPairPotential q) f) p)

/-- The M₂ preparation leaves the terminal radial vector unchanged. -/
def constantPairLaw {T : ℝ} (hT : 0<T) (m κ : ℝ) (q : ℤ) :=
  (neutralContinuousHopLaw m κ hT).withDensity fun p =>
    ENNReal.ofReal (seamConstantPairWeight q T p.1)

/-- The common diagonal Gauss character and volume, matching isolated
legs and distinct pair potentials, with the actual slab integrals in
both branches. The variable t of the jets is squared electric charge. -/
theorem seam_selection_uv {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    {q : ℤ} (hq : q≠0) (b : CellBasis) :
    (∀ a c, (∫ ζ : SeamCircle, seamCharacter q (-q) (a+ζ) (c+ζ) ∂AddCircle.haarAddCircle) =
      seamCharacter q (-q) a c) ∧
    (∀ r : ℝ,0<r →
      let M₁ := seamMetric 1 (r^8)
      let M₂ := seamMetric (r^8) 1
      M₁.PosDef ∧ M₂.PosDef ∧ √M₁.det = r^4 ∧ √M₂.det = r^4 ∧
      (∀ i : Fin 2, seamForm M₁⁻¹ (Pi.single i 1) = (1+(r^8)⁻¹)/2 ∧
        seamForm M₂⁻¹ (Pi.single i 1) = (1+(r^8)⁻¹)/2) ∧
      seamForm M₁⁻¹ ((q:ℝ) • seamDifference) = singularPairPotential q r ∧
      seamForm M₂⁻¹ ((q:ℝ) • seamDifference) = 2*(q:ℝ)^2) ∧
    (let E := ‖UV.CollarEigenmode.greenOperator (seam_pair_scale_pos hq)‖⁻¹
     let X := @cellTimedCost T b
     ∃ u g f : ℝ→ℝ, NormalizedDirichletMode (3*seamPairScale q) E u g ∧
       (∀ r ∈ Ioo 0 1,0<u r) ∧ Measurable f ∧ (∃ C,∀ r,f r∈Icc 0 C) ∧
       (∀ r ∈ Ioo 0 1,(r^2*neutralProfile r)*f r=u r) ∧
       (let ν := singularPairLaw hT m κ q f
        (∀ n : ℕ, Integrable (fun p => X p^n) ν) ∧
        (∀ n : ℕ, iteratedDerivWithin n (fun t : ℝ => ∫ p, exp (-(t*X p)) ∂ν) (Ici 0) 0 =
          (-1:ℝ)^n * ∫ p, X p^n ∂ν))) ∧
    (let ν := constantPairLaw hT m κ q
     let X := @cellTimedCost T b
     let L := fun t : ℝ => ∫ p, exp (-(t * X p)) ∂ν
     (∀ n : ℕ, n ≤ 9 → Integrable (fun p => X p ^ n) ν) ∧
       (¬ Integrable (fun p => X p ^ 10) ν) ∧
       (∀ n : ℕ, n ≤ 9 → iteratedDerivWithin n L (Ici 0) 0 = (-1:ℝ)^n * ∫ p, X p^n ∂ν) ∧
       Tendsto (fun e : ℝ => (L (e^2) - chargeMomentPolynomial ν X (e^2))/e^20) (𝓝[>] 0) atTop) := by
  refine ⟨fun a c => by rw [seam_diagonal_gauss_projection,if_pos rfl],
    fun _ hr => seam_distinct_pair_energies hr q,?_,seam_constant_pair_threshold hT hk hm q b⟩
  intro E X
  obtain ⟨u,g,hU,hp,_,_,mom⟩ := seam_pair_charged_ground hq
  have hj := seam_pair_scale_pos hq
  obtain ⟨f,mf,⟨C,cap⟩,fr⟩ := selection_terminal_ratio (by positivity) hU hp
  obtain ⟨mV,pV,_⟩ := singular_pair_data q
  obtain ⟨mw,bw⟩ := selection_slab_data (T:=T) _ f mV pV mf cap
  refine ⟨u,g,f,hU,hp,mf,⟨C,cap⟩,fr,?_⟩
  exact marked_pair_jet hT hk hm hU mom _ mw (fun s _ => bw s)
    (singular_pair_marginal hT hq hU f mf cap fr) b

end UV.SeamAngular
