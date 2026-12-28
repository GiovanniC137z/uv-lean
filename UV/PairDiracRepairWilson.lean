import UV.PairDiracRepairTemporal
import UV.PairDiracRepairShift

/-! All the labels on one straight lifted chord. The real interpolation parameters are independent for different insertions. Polarizations are unit vectors in the fixed spatial plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

structure Leg (X : Type) [MeasurableSpace X] where
  kind : Kind
  mode : X → Site
  measurable : Measurable mode
  momentum : Site → K
  direction : Site → UnitVector Spatial
  aligned : ∀ j,kind = .coulomb → momentum j = ‖momentum j‖ • (direction j).val
  transverse : ∀ j,kind = .transverse → ⟪momentum j,(direction j).val⟫ = 0
  freq : X → ℝ
  freq_meas : Measurable freq
  fraction : X → ℝ
  fraction_meas : Measurable fraction
  inside : ∀ x, fraction x ∈ Icc 0 1

variable {X : Type} [MeasurableSpace X] {n : ℕ}
abbrev Chord (X : Type) [MeasurableSpace X] (n : ℕ) := Fin n → Leg X
def kick (d : Leg X) (x : X) := d.momentum (d.mode x)
def axis (l : Chord X n) (x : X) : Directions n := fun i => (l i).direction ((l i).mode x)
def shift (l : Chord X n) (x : X) := ∑ i,(l i).fraction x • kick (l i) x
def transfer (l : Chord X n) (x : X) := ∑ i,kick (l i) x
def size (l : Chord X n) (x : X) := ∏ i,(1+‖kick (l i) x‖)
def phases (a : ℝ) (l : Chord X n) (x : X) (t : ℝ) :=
  ∏ i,markFactor a (l i).kind ((l i).freq x) t (kick (l i) x)
def bill (a : ℝ) (l : Chord X n) (x : X) :=
  ∏ i,endCost a (l i).kind ((l i).freq x) (kick (l i) x)

theorem kick_meas (d : Leg X) : Measurable (kick d) :=
  (measurable_of_countable d.momentum).comp d.measurable

theorem shift_meas (l : Chord X n) : Measurable (shift l) :=
  Finset.measurable_fun_sum _ fun i _ => (l i).fraction_meas.smul (kick_meas _)

theorem transfer_meas (l : Chord X n) : Measurable (transfer l) :=
  Finset.measurable_fun_sum _ fun i _ => kick_meas (l i)

theorem size_one (l : Chord X n) (x : X) : 1 ≤ size l x :=
  by
    have h : (∏ _ : Fin n,(1:ℝ)) ≤ size l x :=
      Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ =>
        le_add_of_nonneg_right (norm_nonneg (kick (l i) x))
    simpa only [Finset.prod_const_one] using h

theorem bill_pos (a : ℝ) (l : Chord X n) (x : X) : 0 < bill a l x :=
  Finset.prod_pos fun i _ => end_pos a (l i).kind ((l i).freq x) (kick (l i) x)

theorem phase_meas (a : ℝ) (l : Chord X n) :
    Measurable (fun z : X × ℝ => phases a l z.1 z.2) := by
  refine Finset.measurable_fun_prod _ (fun i _ => ?_)
  have hp : Measurable (fun z : X × ℝ => kick (l i) z.1) :=
    (kick_meas (l i)).comp measurable_fst
  have hf : Measurable (fun z : X × ℝ => (l i).freq z.1) :=
    (l i).freq_meas.comp measurable_fst
  unfold markFactor
  refine Measurable.mul (by fun_prop) ?_
  cases (l i).kind with
  | transverse =>
    unfold openingFourierWave
    fun_prop
  | coulomb =>
    apply Measurable.mul
    · exact Complex.continuous_ofReal.measurable.comp hp.norm
    · exact pulse_at hf measurable_snd

theorem phase_cost {T a C : ℝ} (hb : ∀ (b : Kind) (ν : ℝ) (p : K) (t : ℝ), t ∈ Icc 0 T →
      (1+‖p‖)*‖markFactor a b ν t p‖ ≤ C*endCost a b ν p)
    (l : Chord X n) (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    size l x * ‖phases a l x t‖ ≤ C^n * bill a l x := by
  rw [size,phases,norm_prod,←Finset.prod_mul_distrib]
  apply (Finset.prod_le_prod (fun i _ => mul_nonneg
    (by positivity) (norm_nonneg _)) (fun i _ => hb _ _ _ t ht)).trans_eq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,bill]

end UV.FixedShell
