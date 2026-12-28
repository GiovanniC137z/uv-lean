import UV.OpticalEndpointReal
import UV.OpticalEndpointOutgoing

/-! Conjugation and locality of the two-slot evolution, including the complementary occupation. The onsite normalization splits exactly across the two half evolutions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V W L R : ℝ→ℂ} {T : ℝ}

theorem mirror_hop (m : ℝ) (w : ℂ) (z : Pair) :
    mirror (drive m w z)=drive m (conj w) (mirror z) := by
  change (conj (-(m:ℂ)*z.1+w*z.2),conj (conj w*z.1+(m:ℂ)*z.2)) =
    (-(m:ℂ)*conj z.1+conj w*conj z.2,conj (conj w)*conj z.1+(m:ℂ)*conj z.2)
  simp only [map_add,map_mul,map_neg,Complex.conj_ofReal]

theorem adj_iter (m : ℝ) (v : Continuous V) (n : ℕ) (t : ℝ) :
    mirror (iter m V n t)=iter m (fun s=>conj (V s)) n t := by
  induction n generalizing t with
  | zero => simp [iter,mirror_pair]
  | succ n ih =>
    rw [iter,iter,←mirror.intervalIntegral_comp_comm ((driven m v (iter_ct m V v n)).intervalIntegrable 0 t)]
    simp_rw [mirror_hop,ih]

theorem adj_series (m : ℝ) (v : Continuous V) (t : ℝ) :
    mirror (series m V t)=series m (fun s=>conj (V s)) t := by
  have a := (series_sum m v t).mapL mirror
  simp_rw [adj_iter m v] at a
  exact a.unique (series_sum m (continuous_star.comp v) t)

theorem local_iter (m : ℝ) (h : EqOn V W (Icc 0 T)) (n : ℕ) :
    EqOn (iter m V n) (iter m W n) (Icc 0 T) := by
  induction n with
  | zero => exact fun _ _=>rfl
  | succ n ih =>
    intro t ht
    rw [iter,iter]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    have a : s∈Icc (0:ℝ) T := ⟨hs.1,hs.2.trans ht.2⟩
    simp only [h a,ih a]

theorem local_series (m : ℝ) (h : EqOn V W (Icc 0 T)) (ht : 0≤T) :
    series m V T=series m W T := by
  unfold series
  exact tsum_congr fun n=>local_iter m h n (right_mem_Icc.mpr ht)

def offSlot (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := (exp (-(m*t)):ℂ)*x m V t

theorem reflect_entry (m : ℝ) (hT : 0<T) (v : Continuous V) (r : Continuous R)
    (hl : EqOn V L (Icc 0 (T/2)))
    (hr : EqOn (fun s=>V (T-s)) R (Icc 0 (T/2))) :
    diagonal m V T =
      offSlot m L (T/2) * conj (offSlot m R (T/2)) +
      diagonal m L (T/2) * conj (diagonal m R (T/2)) := by
  have e := (constant_w m T v (T/2)).symm
  have er : EqOn (turn T V) (fun s=>conj (R s)) (Icc 0 (T/2)) :=
    fun _ hs=>congrArg _ (hr hs)
  have d : exp (-(m*T))=exp (-(m*(T/2)))*exp (-(m*(T/2))) := by rw [←exp_add];congr 1;ring
  unfold wronskian a b at e
  rw [show T-T/2=T/2 by ring] at e
  rw [diagonal,e,d,Complex.ofReal_mul]
  unfold offSlot diagonal x y
  rw [local_series m hl (half_pos hT).le,local_series m er (half_pos hT).le,
    ←adj_series m r,mirror_pair,map_mul,map_mul,Complex.conj_ofReal]
  simp only
  ring

end Flow

end UV.OpticalMoment
