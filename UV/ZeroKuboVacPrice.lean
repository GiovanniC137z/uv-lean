import UV.ZeroKuboVacAllocate

/-! Uniform summability of the complete return density after the loss of two powers of the hop count and four powers of the length. The zero winding is kept explicitly. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R)
def fee (m σ g R : ℝ) (d : Walk n) :=
  orderedHopPathEnvelope m σ g 2 4 d + orderedHopWindRemainder m σ g (side R) 2 4 d
def bill (m σ g R : ℝ) (n : ℕ) := ∫ d : Walk n,fee m σ g R d
def cost (m σ g R : ℝ) (w : Wind) (d : Walk n) :=
  orderedHopWindCost m σ g (side R) 2 4 w d

include hR in
theorem large : 1≤side R := by unfold side;nlinarith [Real.pi_gt_three]

include hs in
theorem fee_nn (m g R : ℝ) (d : Walk n) : 0≤fee m σ g R d :=
  add_nonneg (orderedHop_path_envelope_nonneg hs _ _ _) (tsum_nonneg (fun w => by
    split <;> first | exact le_rfl | exact orderedHop_wind_cost_nonneg hs _ _ _ _ _ _ _))

include hs in
theorem bill_nn (m g R : ℝ) (n : ℕ) : 0≤bill m σ g R n :=
  integral_nonneg (fee_nn hs m g R)

include hs hg
theorem fees :
    ∃ C : ℝ,0≤C ∧ ∀ R : ℝ,1≤R →
      (∀ n : ℕ,Integrable (fee (n:=n) m σ g R)) ∧
      Summable (bill m σ g R) ∧ (∑' n,bill m σ g R n) ≤ C := by
  obtain ⟨hi,hz⟩ := orderedHop_path_moments_summable hs hg 2 4
  obtain ⟨δ,C,hd,hc,h⟩ := orderedHop_all_winding_error hs hg 2 4
  refine ⟨(∑' n : ℕ,∫ d : Walk n,orderedHopPathEnvelope m σ g 2 4 d)+C,
    add_nonneg (tsum_nonneg (fun _ => integral_nonneg
      (fun d => orderedHop_path_envelope_nonneg hs _ _ d))) hc,?_⟩
  intro R hr
  obtain ⟨hj,hw,he⟩ := h (side R) (large hr)
  refine ⟨fun n => (hi n).add (hj n),?_⟩
  let F (n : ℕ) := ∫ d : Walk n,orderedHopPathEnvelope m σ g 2 4 d
  let G (n : ℕ) := ∫ d : Walk n,orderedHopWindRemainder m σ g (side R) 2 4 d
  have heq : bill m σ g R=fun n => F n+G n := funext fun n => integral_add (hi n) (hj n)
  rw [heq]
  refine ⟨hz.add hw,?_⟩
  rw [Summable.tsum_add (show Summable F from hz) (show Summable G from hw)]
  exact add_le_add le_rfl (he.trans (mul_le_of_le_one_left hc
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (zero_le_one.trans (large hr))))))

include hR
theorem cost_sum (d : Walk n) :
    (∑' w, ENNReal.ofReal (cost m σ g R w d))=ENNReal.ofReal (fee m σ g R d) := by
  let F (w) := if w=0 then 0 else cost m σ g R w d
  have hf : Summable F := orderedHop_nonzero_cost_summable hs hg (large hR) 2 4 d
  have hn (w) : 0≤F w := by
    unfold F
    split
    · exact le_rfl
    exact orderedHop_wind_cost_nonneg hs _ _ _ _ _ _ _
  have hz : cost m σ g R 0 d=orderedHopPathEnvelope m σ g 2 4 d :=
    orderedHop_zero_winding_density ..
  have he (w) : ENNReal.ofReal (cost m σ g R w d) =
      (if w=0 then ENNReal.ofReal (orderedHopPathEnvelope m σ g 2 4 d) else 0)+
      ENNReal.ofReal (F w) := by by_cases hw : w=0 <;> simp [hw,F,hz]
  simp_rw [he]
  rw [ENNReal.tsum_add,tsum_ite_eq,← ENNReal.ofReal_tsum_of_nonneg hn hf,
    ← ENNReal.ofReal_add (orderedHop_path_envelope_nonneg hs _ _ _) (tsum_nonneg hn)]
  rfl

theorem integrated_cost (n : ℕ) :
    (∑' w,∫⁻ d : Walk n,ENNReal.ofReal (cost m σ g R w d))=
      ENNReal.ofReal (bill m σ g R n) := by
  obtain ⟨_,_,h⟩ := fees hs hg
  have hp (w : Wind) :
      AEMeasurable (fun d : Walk n => ENNReal.ofReal (cost m σ g R w d)) volume :=
    (orderedHop_wind_cost_cont m σ g (side R) 2 4 w).measurable.ennreal_ofReal.aemeasurable
  rw [←lintegral_tsum hp]
  simp_rw [cost_sum hs hg hR]
  exact (ofReal_integral_eq_lintegral_ofReal ((h R hR).1 n)
    (ae_of_all _ fun d => fee_nn hs _ _ _ d)).symm

end UV.SlabPhoton.Vacuum
