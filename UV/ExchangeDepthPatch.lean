import UV.ExchangeDepthJacobian
import UV.ExchangeDepthPowers

/-! A genuine subset of the joint hopping measure, with the neutral radial process and zero winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable {L : ℝ}
def patch (T L ρ : ℝ) : Set (Cross T) :=
  originWindow T ρ ×ˢ (gapSet ρ ×ˢ patchMark L ρ)

theorem patch_meas (T : ℝ) (hL : 0<L) {ρ : ℝ} (p : 0<ρ) : MeasurableSet (patch T L ρ) :=
  (origin_meas ..).prod ((gaps_meas _).prod (patchMark_meas hL p))

def small (T : ℝ) := min (1/2) (T/24)
theorem small_pos (hT : 0<T) : 0<small T := by unfold small; positivity

theorem patch_span (hT : 0<T) {ρ : ℝ} (p : ρ∈Ioc (0:ℝ) (small T))
    {q : Cross T} (h : q∈patch T L ρ) :
    q∈ordered T ∧ stopAt q-beginAt q≤6*ρ^8 ∧
      ∀ v∈Icc (beginAt q) (stopAt q),(path q).val v ∈ Icc (ρ/2) (2*ρ) := by
  have g (i) : gaps q i ∈ Ioc (ρ^8) (2*ρ^8) := h.2.1 i (mem_univ _)
  have b : beginAt q∈Ioc (T/4) (T/2) := h.1.1
  have p₁ := p.2.trans (min_le_left (1/2) (T/24))
  have p₂ := p.2.trans (min_le_right (1/2) (T/24))
  have z := pow_le_of_le_one p.1.le (show ρ≤1 by linarith) (by decide : (8:ℕ) ≠ 0)
  have len : stopAt q-beginAt q≤6*ρ^8 := by
    unfold stopAt third second
    linarith only [(g 0).2,(g 1).2,(g 2).2]
  have ok : q∈ordered T := ⟨by linarith only [b.1,hT],
    fun i => (pow_pos p.1 8).trans (g i).1, by linarith only [len,b.2,z,p₂,hT]⟩
  refine ⟨ok,len,?_⟩
  intro v hv
  exact band_path hT (r:=path q) h.1.2.2
    (s:=beginAt q) ⟨ok.1.le,by linarith only [b.2,hT]⟩
    ⟨ok.1.le.trans hv.1,hv.2.trans ok.2.2.le⟩ ⟨p.1,p₁⟩ h.1.2.1
    (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv.1)]; linarith only [hv.2,len])

def patchConstant (L c : ℝ) :=
  ENNReal.ofReal c * (volume (exchangeBaseWindow L)*volume exchangeWindow)

theorem patchConstant_pos (hL : 0<L) {c : ℝ} (hc : 0<c) : 0<patchConstant L c :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
    (ENNReal.mul_pos (exchange_base_positive hL).2.ne' exchange_window_positive.2.ne').ne'

theorem patch_mass (hT : 0<T) (hL : 0<L) :
    ∃ R>0, ∃ c : ℝ≥0∞,0<c ∧ ∀ ρ∈Ioc (0:ℝ) R,
      c*ENNReal.ofReal (windowVol ρ) ≤ crossLaw hT L (patch T L ρ) := by
  obtain ⟨R,hR,a,ha,o⟩ := origin_bound hT
  refine ⟨min R (small T),lt_min hR (small_pos hT),patchConstant L a,patchConstant_pos hL ha,?_⟩
  intro ρ p
  have b := o ρ ⟨p.1,p.2.trans (min_le_left ..)⟩
  have sub : patch T L ρ ⊆ ordered T := fun _ h => (patch_span hT
    ⟨p.1,p.2.trans (min_le_right ..)⟩ h).1
  rw [crossLaw,Measure.restrict_apply (patch_meas T hL p.1),inter_eq_left.mpr sub,
    patch,fullLaw,Measure.prod_prod,Measure.prod_prod,patch_volume hL,gaps_volume]
  apply le_trans _ (mul_le_mul_right' b _)
  have hp := p.1
  rw [patchConstant,windowVol,ENNReal.ofReal_mul ha.le,ENNReal.ofReal_mul (pow_nonneg hp.le _),
    ENNReal.ofReal_mul (pow_nonneg hp.le _)]
  exact le_of_eq (by simp only [mul_comm,mul_left_comm,mul_assoc])

theorem patch_floor (hT : 0<T) (hL : 0<L) (hk : 0<κ) (hm : 0<m) (ℓ : ℤ) (j : ℕ) :
    ∃ R>0, ∃ C : ℝ≥0∞,0<C ∧ ∀ ρ∈Ioc (0:ℝ) R, ∀ flip : Bool,
      C ≤ ∫⁻ q in patch T L ρ, ENNReal.ofReal
        (crossedTerm hT L κ m ℓ (exchangeSineProbe L T) flip (critical j) j q) ∂crossLaw hT L := by
  obtain ⟨r₁,p₁,c,hc,mass⟩ := patch_mass hT hL
  obtain ⟨r₂,p₂,a,ha,cost⟩ := point_floor hT hL hk hm ℓ j
  refine ⟨min (small T) (min r₁ r₂),lt_min (small_pos hT) (lt_min p₁ p₂),
    ENNReal.ofReal a*c,ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ha).ne' hc.ne',?_⟩
  intro ρ p flip
  have h := p.2.trans (min_le_right ..)
  have b := mass ρ ⟨p.1,h.trans (min_le_left ..)⟩
  have w := windowVol_pos p.1
  have e : ENNReal.ofReal a*c = ENNReal.ofReal (a/windowVol ρ)*(c*ENNReal.ofReal (windowVol ρ)) := by
    rw [mul_left_comm,←ENNReal.ofReal_mul (div_nonneg ha.le w.le),div_mul_cancel₀ _ w.ne',mul_comm]
  rw [e]
  refine (mul_le_mul_left' b _).trans ?_
  refine le_trans (b:=∫⁻ _ in patch T L ρ, ENNReal.ofReal (a/windowVol ρ) ∂crossLaw hT L)
    (by simp) (setLIntegral_mono' (patch_meas T hL p.1) ?_)
  intro q hq
  obtain ⟨good,span',tube⟩ := patch_span hT ⟨p.1,p.2.trans (min_le_left ..)⟩ hq
  obtain ⟨y,hy,ey⟩ := hq.2.2.2.2
  have lb := cost ρ ⟨p.1,h.trans (min_le_right ..)⟩ q good hq.2.2.1 hq.2.2.2.1
    ⟨y,hy,ey.symm⟩ span' tube flip
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ w).mpr (lb.trans_eq (mul_comm ..)))

end UV.BandExchange
