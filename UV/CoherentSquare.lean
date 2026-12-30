import UV.CoherentSeparate
import UV.CoherentAmplitude

/-! Integrate the complete coherent square before any law of durations. The one-mark case is included and empty products equal one. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



def uncut (w : ℝ) (t : Fin (h+1) → ℝ) (k : Fin (h+1) → Space n) :=
  exp (-(Q w t k)/(2*w))
def product (w : ℝ) (t : Fin (h+1) → ℝ) (n : ℕ) :=
  ∏ i : Fin h, spread w (t i.succ - t i.castSucc)^(-(n:ℝ)/2)

theorem product_split (w : ℝ) (t : Fin (h+2) → ℝ) (n : ℕ) :
    product w t n=spread w (gap t)^(-(n:ℝ)/2)*product w (tail t) n := by
  rw [product, Fin.prod_univ_succ]
  rfl

theorem split_uncut (hw : 0<w) {t : Fin (h+2) → ℝ} (ht : StrictMono t)
    (x : Space n) (k : Fin (h+1) → Space n) :
    uncut w t (Fin.cons x k)=heat (spread w (gap t)/(2*w)) x *
      uncut w (tail t) (k+shift w t x) := by
  have he : merge w t (Fin.cons x k)=k+shift w t x := by
    have ht' : tail (Fin.cons x k)=k := by funext i; simp [tail]
    simp [merge,ht']
  rw [uncut,q_merge w ht,he,Fin.cons_zero,uncut,heat,←exp_add]
  congr 1
  field_simp
  ring

theorem uncut_mass (hw : 0<w) {t : Fin (h+1) → ℝ} (ht : StrictMono t) (n : ℕ) :
    Integrable (uncut w t) (momenta (h+1) n) ∧
    (∫ k,uncut w t k ∂momenta (h+1) n)=factor w n^(h+1)*product w t n := by
  induction h with
  | zero =>
    have he : uncut (n:=n) w t=fun k => heat (1/(2*w)) (k 0) := by
      funext k
      rw [uncut,q_single,heat]
      ring_nf
    rw [he]
    have a := first_slot (gaussian_int (by positivity : 0<1/(2*w)) n)
    exact ⟨a.1,by rw [a.2,gaussian_first hw];simp [product]⟩
  | succ h ih =>
    obtain ⟨hit,het⟩ := ih (tail_inc ht)
    have hv := spread_pos hw (gap_pos ht)
    have c : Continuous (uncut (n:=n) w t) := by unfold uncut Q;fun_prop
    obtain ⟨i,e⟩ := separate c (fun _ => (exp_pos _).le)
      (gaussian_int (by positivity : 0<spread w (gap t)/(2*w)) n) hit
      (shift w t) (split_uncut hw ht)
    refine ⟨i,?_⟩
    rw [e,gaussian_factor hw hv,het,pow_succ _ (h+1),product_split]
    ring

theorem coherent_square (hw : 0<w) {t : Fin (h+1) → ℝ} (ht : StrictMono t) (n : ℕ) :
    Integrable (fun k => ‖amplitude w t k‖^2) (momenta (h+1) n) ∧
    (∫ k, ‖amplitude w t k‖^2 ∂momenta (h+1) n) =
      exp (-2*energy w n*duration t)*(w/(2*π))^((n:ℝ)*(h+1)/2)*
        ∏ i : Fin h,(1-exp (-2*w*(t i.succ-t i.castSucc)))^(-(n:ℝ)/2) := by
  have he (k : Fin (h+1) → Space n) :
      ‖amplitude w t k‖^2 = exp (-2*energy w n*duration t)*uncut w t k := by
    rw [amplitude_exact hw ht,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,
      sq,←exp_add,uncut,←exp_add]
    congr 1
    ring
  simp_rw [he]
  obtain ⟨hi,hu⟩ := uncut_mass hw ht n
  refine ⟨hi.const_mul _,?_⟩
  have hs (r : ℝ) : spread w r=1-exp (-2*w*r) := by
    rw [spread,drift,sq,←exp_add]
    ring_nf
  rw [integral_const_mul,hu,factor,←Real.rpow_mul_natCast (by positivity),←mul_assoc,product]
  simp_rw [hs]
  push_cast
  ring_nf

end UV.CoherentVisit
