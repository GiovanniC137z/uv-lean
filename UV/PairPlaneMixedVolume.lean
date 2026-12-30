import UV.PairPlaneMixedLeibniz

/-! Sharp heat power after the matrix-free mixed derivative, momentum integral and simplex integral. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def markedRow (e : Fin j → ℕ) (a : Pol j) (p : Row j) (w : Fin d → Row j)
    (t : ℝ) (u : Times j) (k : Momentum) :=
  iteratedFDeriv ℝ d (row e a t u) (fun l => k + p l) w

def mixedPrice (e : Fin j → ℕ) (d : ℕ) :=
  (2*π)^2 * area e * leibnizPrice j d

theorem mixedPrice_nn (e : Fin j → ℕ) (d : ℕ) : 0 ≤ mixedPrice e d :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (area_nn e)) (leibnizPrice_nn _ _)

variable {t : ℝ}

theorem marked_momentum_bound (e : Fin j → ℕ) (he : ∀ i, e i ≤ 1)
    (a : Pol j) (p : Row j) (w : Fin d → Row j) (ht : 0 < t)
    {u : Times j} (hu : u ∈ simplex j t) :
    (∫⁻ k, ‖markedRow e a p w t u k‖ₑ) ≤
      ENNReal.ofReal (leibnizPrice j d * (√t)^d * (∏ i, ‖w i‖) * ((2*π)^2/t^2)) *
        ENNReal.ofReal (weight e u) := by
  have hn := leibnizPrice_nn j d
  have hw := weight_nn e u
  have hsum : ∑ i, gaps t u i = t := by rw [Fin.sum_univ_castSucc]; simp [gaps]
  have h := LocalLaws.shifted_gaussian p (gaps t u) (fun i => ((longest_gap hu).1 i).le) ht hsum
  let b := leibnizPrice j d * (√t)^d * (∏ i, ‖w i‖) * weight e u
  have hb : 0 ≤ b := by unfold b; positivity
  apply le_trans (b := ∫⁻ k, ENNReal.ofReal b *
    ENNReal.ofReal (exp (-(∑ i,gaps t u i * ‖k+p i‖^2)/2)))
  · apply lintegral_mono
    intro k
    dsimp only
    rw [← ENNReal.ofReal_mul hb,← ofReal_norm_eq_enorm]
    apply ENNReal.ofReal_le_ofReal
    unfold markedRow
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (row_bound e he a hu (fun i => k+p i) d)
      (by positivity : 0 ≤ ∏ i, ‖w i‖)).trans_eq ?_
    unfold b
    ring
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left h (zero_le _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hb,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold b
  ring

theorem marked_simplex_bound (e : Fin j → ℕ) (he : ∀ i, e i ≤ 1)
    {c : ℕ} (hd : d = (∑ i,e i) + 2*c) (a : Pol j) (p : Row j)
    (w : Fin d → Row j) (ht : 0 < t) :
    (∫⁻ u in simplex j t, ∫⁻ k, ‖markedRow e a p w t u k‖ₑ) ≤
      ENNReal.ofReal (mixedPrice e d * (∏ i, ‖w i‖) * t^(j+c)/t^2) := by
  refine le_trans (lintegral_mono_ae ((ae_restrict_mem (simplex_measurable j t)).mono
    fun _ hu => marked_momentum_bound e he a p w ht hu)) ?_
  have hf := leibnizPrice_nn j d
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,weight_mass e he ht,
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  unfold mixedPrice
  rw [show (√t)^d = (√t)^(∑ i,e i) * t^c by rw [hd,pow_add,pow_mul,sq_sqrt ht.le],pow_add]
  field_simp

end UV.PairPlane.Rooted
