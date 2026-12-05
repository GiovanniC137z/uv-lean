import UV.ThermalPairPhysicalTimeCycle
import UV.ThermalPairCARMatchings

/-! A sharp ordered CAR edge on the physical thermal interval compared
with its half-odd twisted circle line, including the sign on crossing the
period and the integer vertex characters on a closed cycle. -/
noncomputable section
namespace UV.ThermalPair.CARTrace
open Real Set UV.SectorPlane
open scoped NNReal

def edgePhase (ω t : ℝ) := Complex.exp (Complex.I*(ω:ℂ)*(t:ℂ))

theorem edgePhase_add (ω x y : ℝ) : edgePhase ω (x+y)=edgePhase ω x*edgePhase ω y := by
  simp only [edgePhase,Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem reverse_time {β d m : ℝ} (hb : 0<β) (hd : 0<d) (hm : 0<m)
    (i : PairFermionMode) {t s : ℝ≥0} (hs : s≤t) (ht : (t:ℝ)≤β) :
    timedContraction β d m ((true,i),t) ((false,i),s) =
      forwardTime β d m i i (β - ((t:ℝ)-s)) := by
  have h₁ : 0≤(t:ℝ)-s := sub_nonneg.mpr hs
  have h₂ : (t:ℝ)-s≤β := (sub_le_self _ s.property).trans ht
  have a : 0≤β-((t:ℝ)-s) := sub_nonneg.mpr h₂
  have b : β-((t:ℝ)-s)≤β := sub_le_self _ h₁
  rw [timed_contraction_trace hb hd hm _ _ _ _ hs ht,forwardTime,dif_pos ⟨a,b⟩]
  have h := neg_inj.mp ((ordered_rows hb hd hm h₁ h₂ i i).2)
  exact h.trans (ordered_rows hb hd hm a b i i).1.symm

/-- The two orientations of an ordered contraction give the two
representatives of a circle difference. On the reversed edge the wrap
at β contributes the fermion sign even before any frequency integration. -/
theorem timed_edge_circle {β d m : ℝ} [hb : Fact (0<β)] (hd : 0<d) (hm : 0<m)
    (u : ℝ) (q : ℤ) (i : PairFermionMode) (creation : Bool) (t s : ℝ≥0)
    (hs : s<t) (ht : (t:ℝ)<β) :
    let Δ : ℝ := (t:ℝ)-s
    let δ : ℝ := if creation then -Δ else Δ
    let ω := Graph.fermionFrequency (2*π/β) q
    chargedCircle (β:=β) d u m q i (δ : AddCircle β) =
      (if creation then -1 else 1 : ℂ)*edgePhase ω δ*(Graph.heat d u i.2:ℂ)*
        timedContraction β d m ((creation,i),t) ((!creation,i),s) := by
  intro Δ δ ω
  have h₁ : 0<Δ := sub_pos.mpr hs
  have h₂ : Δ<β := (sub_le_self _ s.property).trans_lt ht
  cases creation with
  | false =>
    have h := charged_circle_trace hd hm u q i ⟨h₁,h₂.le⟩
    have eq : timedContraction β d m ((false,i),t) ((true,i),s) = forwardTime β d m i i Δ := by
      rw [timed_contraction_trace hb.out hd hm _ _ _ _ hs.le ht.le,forwardTime,dif_pos ⟨h₁.le,h₂.le⟩]
      rfl
    simpa [δ,ω,edgePhase,eq,mul_comm,mul_assoc,mul_left_comm] using h
  | true =>
    have h := charged_circle_trace hd hm u q i (show β-Δ ∈ Ioc 0 β from ⟨sub_pos.mpr h₂,sub_le_self _ h₁.le⟩)
    have e : ((β-Δ:ℝ):AddCircle β) = ((-Δ:ℝ):AddCircle β) := by
      rw [AddCircle.coe_sub,AddCircle.coe_neg,AddCircle.coe_period,zero_sub]
    have ph : edgePhase ω (β-Δ) = (-1:ℂ)*edgePhase ω (-Δ) := by
      rw [sub_eq_add_neg,edgePhase_add,show edgePhase ω β = -1 from fermion_phase hb.out q]
    change chargedCircle d u m q i _ = (Graph.heat d u i.2:ℂ)*(edgePhase ω (β-Δ)*_) at h
    rw [e,ph] at h
    simpa [δ,reverse_time hb.out hd hm i hs.le ht.le,Δ,mul_comm,mul_assoc,mul_left_comm] using h

/-- Half-odd frequencies on the closed directed cycle leave integer
vertex characters. Both signs of a half-odd frequency can be written
with the same +1/2 by using the reversed integer −n−1. -/
theorem cycle_edge_phases {n : ℕ} (T : ℝ) (k : Fin n → ℤ) (s : Equiv.Perm (Fin n))
    (t : Fin n → ℝ) :
    (∏ i,edgePhase (Graph.fermionFrequency T (k i)) (t i-t (s i))) =
      ∏ i,edgePhase (T*((k i-k (s.symm i):ℤ):ℝ)) (t i) := by
  simp only [edgePhase,←Complex.exp_sum]
  congr 1
  have perm : (∑ i, ((k i:ℤ):ℂ)*(t (s i):ℂ)) =
      ∑ i, ((k (s.symm i):ℤ):ℂ)*(t i:ℂ) := by
    simpa using (Equiv.sum_comp s (fun i => ((k (s.symm i):ℤ):ℂ)*(t i:ℂ)))
  have perm' := Equiv.sum_comp s (fun i => (t i:ℂ))
  simp only [Graph.fermionFrequency,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_intCast, Int.cast_sub]
  simp only [mul_assoc,←Finset.mul_sum]
  congr 1
  congr 1
  simp only [add_mul,mul_sub,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,perm,perm']
  ring

end UV.ThermalPair.CARTrace
