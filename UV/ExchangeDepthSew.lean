import UV.ExchangeDepthCrossTerm
import UV.ExchangeDepthTwinGauss
import UV.SwitchedFinishJet

/-! Combine the transverse oscillator spectrum with the instantaneous two-pair charge spectrum. Both squares are formed before integration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open ProbabilityTheory
variable {V L : ℝ}

def transverse (d : ℝ) (x z : Fin 4→Spatial) (u t : Fin 4→ℝ) (a : Mode) :=
  exchangeFrequency d x z u t a.1 a.2

def gaussTerm (d V : ℝ) (p : RadialHistory T) (x z : ℝ → Fin 2→Spatial) (k : OrderedHopWinding) :=
  (∫ ν,exchangeGaussSpectrum (fun _=>d) 0 T (fun v => |p.val v|)
    (fun i v => x v i) (fun i v => z v i) k ν)/(2*π)/V

def fieldFactor (P G e : ℝ) : ℂ :=
  charFun (gaussianReal 0 (2*P).toNNReal) e * charFun (gaussianReal 0 (2*G).toNNReal) e

theorem scalar_gaussian {Y : ℝ} (p : 0≤Y) (e : ℝ) :
    charFun (gaussianReal 0 (2*Y).toNNReal) e = (exp (-(e^2*Y)):ℂ) := by
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  push_cast
  rw [Real.coe_toNNReal _ (by positivity)]
  push_cast
  ring

theorem gaussian_product {P G : ℝ} (p : 0≤P) (g : 0≤G) (e : ℝ) :
    fieldFactor P G e = (exp (-(e^2*(P+G))):ℂ) := by
  rw [fieldFactor,scalar_gaussian p,scalar_gaussian g,←Complex.ofReal_mul,←exp_add,
    mul_add,neg_add]

theorem cross_spectrum (hT : 0<T) (hL : 0<L) (f : Bool) {q : Cross T} (hq : q∈ordered T) :
    let δ := 2*π/L
    let X := crossX f q
    let Z := crossZ L f q
    let F := transverse δ (startPoint q) (step L q) (depth f q) (crossTime f q)
    Integrable F spectralMeasure ∧
    (∫ a,F a ∂spectralMeasure)/(2*L^3)=crossedPhoton L f q ∧
    HasSum (gaussTerm δ (L^3) (path q) X Z) (crossedGauss L f q) ∧
    ∀ e,fieldFactor (crossedPhoton L f q) (crossedGauss L f q) e =
      (exp (-(e^2*crossedCost L f q)):ℂ) := by
  intro δ X Z F
  have hd : 0<δ := by dsimp [δ]; positivity
  have hv := pow_pos hL 3
  have u (i : Fin 4) : 0<depth f q i := (path q).property _ (times_valid hq f i)
  let b := Finset.univ.inf' Finset.univ_nonempty (depth f q)
  have hb : 0<b := (Finset.lt_inf'_iff ..).mpr fun i _ => u i
  obtain ⟨i,_,e⟩ := exchange_frequency_mass hd hb (startPoint q) (step L q)
    (depth f q) (crossTime f q) (fun j => Finset.inf'_le _ (Finset.mem_univ j))
  have g := gauss_sewing hT hd hv (path q) X Z
    (fun a => (crossX_meas f a).comp (measurable_prodMk_left (x:=q)))
    (fun a => (crossZ_meas L f a).comp (measurable_prodMk_left (x:=q)))
  exact ⟨i,congrArg (fun a => a/(2*L^3)) e,g.2,
    gaussian_product (maxwell_nn hv ..) (gaussAction_nn _ hv ..)⟩

theorem pair_spectrum (hT : 0<T) (hd : 0<d) {q : Twin T} (hq : valid q) :
    let V := (2*π/d)^3
    Integrable (directSpec d q) spectralMeasure ∧
    (∫ a,directSpec d q a ∂spectralMeasure)/(2*V)=pairPhoton d q ∧
    HasSum (gaussTerm d V q.1.2 (pairStart q) (pairStep q)) (bothGauss d q) ∧
    ∀ e,fieldFactor (pairPhoton d q) (bothGauss d q) e =
      (exp (-(e^2*twinCost d q)):ℂ) := by
  intro V
  have hv : 0<V := by dsimp [V]; positivity
  have mx : ∀ i, Measurable fun v => pairStart q v i := fun _=>measurable_const
  have mz : ∀ i, Measurable fun v => pairStep q v i := by
    intro i
    fin_cases i
    · exact active_meas.comp (measurable_prodMk_left (x:=left q))
    · exact active_meas.comp (measurable_prodMk_left (x:=right q))
  obtain ⟨i,c,_⟩ := pair_photon_bound hd q hq
  exact ⟨i,c,(gauss_sewing hT hd hv _ _ _ mx mz).2,
    gaussian_product (maxwell_nn hv ..) (gaussAction_nn _ hv ..)⟩

end UV.BandExchange
