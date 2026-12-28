import UV.ExchangeDepthPatch

/-! Disjoint physical depth bands force logarithmic divergence on the zero-winding chart. The critical moment is 55 + 2j. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped Function
attribute [local instance] Real.fact_zero_lt_one
variable {L R : ℝ}

def radius (R : ℝ) (k : ℕ) := R*(1/2:ℝ)^k
def slices (T L R : ℝ) (k : ℕ) := patch T L (radius R k)
def contractible (T : ℝ) := {q : Cross T | wind q=0}
def truncated (T R : ℝ) (n : ℕ) :=
  {q : Cross T | wind q=0 ∧ radius R n < (path q).val (beginAt q)}

theorem radius_mem (hR : 0<R) (k : ℕ) : radius R k ∈ Ioc (0:ℝ) R :=
  ⟨mul_pos hR (by positivity),mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))⟩

theorem smaller (hR : 0<R) {k l : ℕ} (h : k<l) : 3*radius R l/2≤radius R k := by
  have e : radius R l ≤ radius R (k+1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hR.le
  rw [show radius R (k+1)=radius R k/2 by unfold radius; rw [pow_succ]; ring] at e
  linarith only [e,(radius_mem hR k).1]

theorem slices_disjoint (T L : ℝ) (hR : 0<R) : Pairwise (Disjoint on slices T L R) := by
  have sep {k l : ℕ} (h : k<l) : Disjoint (slices T L R k) (slices T L R l) := by
    apply Set.disjoint_left.mpr
    intro q h₁ h₂
    exact not_lt_of_ge (h₂.1.2.1.1.2.trans (smaller hR h)) h₁.1.2.1.1.1
  intro i j h
  exact (lt_or_gt_of_ne h).elim (fun e => sep e) (fun e => (sep e).symm)

theorem shells {μ : Measure (Cross T)} {f : Cross T → ℝ≥0∞} {c : ℝ≥0∞}
    (hL : 0<L) (hR : 0<R) (hc : 0<c)
    (floor : ∀ k, c ≤ ∫⁻ q in slices T L R k,f q ∂μ) :
    (∀ n : ℕ, n • c ≤ ∫⁻ q in truncated T R n,f q ∂μ) ∧
    (∫⁻ q in contractible T,f q ∂μ)=⊤ ∧ (∫⁻ q,f q ∂μ)=⊤ := by
  have ms (k : ℕ) : MeasurableSet (slices T L R k) := patch_meas T hL (radius_mem hR k).1
  have d := slices_disjoint T L hR
  have all : (∫⁻ q in contractible T, f q ∂μ)=⊤ := by
    have sub : (⋃ k,slices T L R k) ⊆ contractible T := by
      intro q h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact hk.2.2.1
    apply top_unique
    apply le_trans _ (lintegral_mono_set sub)
    rw [lintegral_iUnion ms d]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α:=ℕ) hc.ne').symm.le.trans (ENNReal.tsum_le_tsum floor)
  refine ⟨?_,all,top_unique (all.symm.le.trans (setLIntegral_le_lintegral _ _))⟩
  intro n
  have sub : (⋃ k∈Finset.range n,slices T L R k) ⊆ truncated T R n := by
    intro q h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    obtain ⟨i,hq⟩ := mem_iUnion.mp hk
    have a : radius R n ≤ radius R k := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_range.mp i).le) hR.le
    exact ⟨hq.2.2.1,a.trans_lt hq.1.2.1.1.1⟩
  apply le_trans _ (lintegral_mono_set sub)
  have pd : Set.PairwiseDisjoint (↑(Finset.range n)) (slices T L R) :=
    fun _ _ _ _ neq => d neq
  rw [lintegral_biUnion_finset pd (fun i _ => ms i)]
  simpa only [Finset.sum_const,Finset.card_range] using Finset.sum_le_sum
    (s:=Finset.range n) (fun i _ => floor i)

def marked (hT : 0<T) (L κ m : ℝ) (ℓ : ℤ) (j : ℕ) (flip : Bool) (q : Cross T) :=
  ENNReal.ofReal (crossedTerm hT L κ m ℓ (exchangeSineProbe L T) flip (critical j) j q)

theorem crossed_diverges (hT : 0<T) (hL : 0<L) (hk : 0<κ) (hm : 0<m) (ℓ : ℤ) (j : ℕ) :
    ∃ R>0, ∃ c : ℝ≥0∞,0<c ∧ ∀ flip : Bool,
      (∀ n : ℕ, n • c ≤ ∫⁻ q in truncated T R n,marked hT L κ m ℓ j flip q ∂crossLaw hT L) ∧
      (∫⁻ q in contractible T,marked hT L κ m ℓ j flip q ∂crossLaw hT L)=⊤ ∧
      (∫⁻ q,marked hT L κ m ℓ j flip q ∂crossLaw hT L)=⊤ := by
  obtain ⟨R,hR,c,hc,b⟩ := patch_floor hT hL hk hm ℓ j
  exact ⟨R,hR,c,hc,fun flip => shells hL hR hc (fun k => b _ (radius_mem hR k) flip)⟩

end UV.BandExchange
