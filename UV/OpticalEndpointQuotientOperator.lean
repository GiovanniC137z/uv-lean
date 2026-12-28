import UV.OpticalEndpointQuotientNormal

/-! Specialize the Hamiltonian graph reduction to the two actual normal variables and the calibrated constitutive readout, including both diagonal and mixed Coulomb terms. -/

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
variable (M : Model)
open CircleClock UV.OmegaPolarization UV.FermionWick UV.MovingGauss
variable {L R : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]

variable {C B Z : Type} [MeasurableSpace C] [MeasurableSpace B] [MeasurableSpace Z]

theorem occupied_energy (O : Occupied C) (e V : ℝ) (m : InteriorPoint × C) :
    HasSum (fun k : NonzeroMode => let p := M.momentum k.val;
      e^2 * Real.exp (-(2*M.apertureAt m.1*‖p‖)) * ‖chargeMode (fun j : Fin (O.count m.2) => O.sign j m.2)
        (fun j : Fin (O.count m.2) => O.point j m.2) p‖^2 / ‖p‖^2 / (2*V))
      (O.coulomb M.δ M.apertureAt e V m) :=
  O.coulomb_hasSum M.hd M.gap M.apertureAt_pos e V m

theorem constitutive_hamiltonian (O : Occupied C) (length : Fin 3→ℝ) (hl : ∀ i,0<length i)
    (e : ℝ) (χ : smoothGauge length) (m : Measure (InteriorPoint×C)) (n : Measure B) [SFinite n]
    (S : Submodule ℂ (Lp ℂ 2 n × Lp ℂ 2 n)) (potential : (InteriorPoint×C)×B → ℝ)
    {η : Measure Z} (H : HopIncidence η (m.prod n)) (K : Z → ℂ)
    (w : Fin 2 → (InteriorPoint×C)×B → ℝ) (core : Set (((InteriorPoint×C)×B) → ℂ))
    (hcore : ∀ f ∈ core, ∀ i x, DifferentiableAt ℝ
      (fun t => f ((chargedNormalChart opticalChart).curve i x t)) 0)
    (u v : Lp ℂ 2 (m.prod n)) :
    let δ := fun i => 2*Real.pi/length i
    let c := O.orbitPhase δ M.apertureAt e (torusGaugeCoefficients length δ χ)
    let P := c ∘ Prod.fst (β:=B)
    let V := ∏ i, length i
    let hP := (O.phase_measurable (cellGap_pos hl) (cellGap_le length) M.apertureAt_m M.apertureAt_pos
      e (torusGaugeCoefficients length δ χ)).comp (measurable_fst (β:=B))
    (phaseUnitary hP u,phaseUnitary hP v) ∈ transitionGraph
      (closure (coreGraph (chargedNormalChart opticalChart) ((fun f x => MovingGauss.phase (P x)*f x) '' core) w P)) S H
      (dressedAmplitude H P K) (fun x => potential x + O.canonicalEnergy length (cellGap_pos hl)
        (cellGap_le length) M.apertureAt_pos e V (physicalQuadrature length hl) x.1) ↔
    (u,v) ∈ transitionGraph (closure (coreGraph (chargedNormalChart opticalChart) core w (fun _ => 0))) S H K
      (fun x => potential x + O.coulomb δ M.apertureAt e V x.1) :=
  physical_gauss_hamiltonian_reduction O length hl M.apertureAt_m M.apertureAt_pos
    opticalChart M.apertureAt_diff e χ m n S potential H K w core hcore u v

end Model

end UV.OpticalMoment
