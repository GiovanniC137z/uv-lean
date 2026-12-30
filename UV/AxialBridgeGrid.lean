import UV.AxialBridgeArms

/-! Sew a radial history against a return link. A mark at any mesh site sees the exact diagonal at the total elapsed time. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialBridge

open UV.OpticalPairVolume UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalMoment.RadialCut
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.OpticalMoment (law)
open ProbabilityTheory
local notation "μ" => radialMeasure
local notation "J" => Ioo (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
attribute [local instance] lawProb
variable {r s h b t u T : ℝ}


theorem marked_grid (hh : 0<h) (ht : 0<t) (n m : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,D t (p (n+m)) (p 0)*f (p m) ∂neutralGridLaw h (n+m))=
    ∫⁻ r,D ((n+m:ℕ)*h+t) r r*f r ∂law := by
  let F (p : NeutralGrid × NeutralGrid) := D t (p.1 0) (p.2 0)*f (p.1 n)
  have hm : Measurable F := by
    have g (k : ℕ) : Measurable (fun p : NeutralGrid => p k) := measurable_pi_apply k
    exact ((D_m t).comp (((g 0).comp measurable_fst).prodMk
      ((g 0).comp measurable_snd))).mul (hf.comp ((g n).comp measurable_fst))
  have he (p) : F (pieces n m p)=D t (p (n+m)) (p 0)*f (p m) := by
    simp [F,pieces,add_comm]
  simp_rw [←he]
  rw [arms hh n m hm]
  apply lintegral_congr
  intro r
  have hu (p : NeutralGrid) :
      (∫⁻ q,F (p,q) ∂run h m r) = D (m*h+t) (p 0) r*f (p n) := by
    have mg : Measurable (D t (p 0)) := (D_m t).comp (measurable_const.prodMk measurable_id)
    have hv : Measurable (fun q : NeutralGrid => D t (p 0) (q 0)) := mg.comp (measurable_pi_apply (0:ℕ))
    dsimp only [F]
    rw [lintegral_mul_const _ hv,read_grid hh ht,symmetric]
  simp_rw [hu]
  rw [advance_grid hh (by positivity) _ _ _ f hf]
  push_cast
  ring_nf

theorem forward_read (ht : 0<t) (n : ℕ) (k : ℕ) (u : ℝ) (hu : 0<u)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,D u (p.val 0) (p.val t)*f (forward t n p k) ∂neutralContinuousRadialLaw ht)=
    ∫⁻ r,D (t+u) r r*f r ∂law := by
  let N : ℕ := 2^n
  let i : Fin (2^n+1) := ⟨N-min k N,Nat.lt_succ_of_le (Nat.sub_le ..)⟩
  let j : Fin (2^n+1) := ⟨N,Nat.lt_succ_self _⟩
  let F (p : Fin (2^n+1)→ℝ) := D u (p j) (p 0)*f (p i)
  have g (k : Fin (2^n+1)) : Measurable (fun p : Fin (2^n+1)→ℝ => p k) := measurable_pi_apply k
  have mg : Measurable (fun p : Fin (2^n+1)→ℝ => D u (p j) (p 0)) :=
    (D_m u).comp ((g j).prodMk (g 0))
  have m : Measurable F := mg.mul (hf.comp (g i))
  have h := congrArg (fun ν => ∫⁻ p,F p ∂ν) (neutral_continuous_radial_grid ht n)
  have mt : Measurable (fun p : RadialHistory t => fun i : Fin (2^n+1) =>
      p.val (t-t*(i.val:ℝ)/(2:ℝ)^n)) := measurable_pi_lambda _ fun _ => ((continuous_eval_const _).comp continuous_subtype_val).measurable
  dsimp only at h
  rw [lintegral_map m mt,lintegral_map m (measurable_pi_lambda _ fun _ => measurable_pi_apply _)] at h
  have eq : t-t*(i.val:ℝ)/(2:ℝ)^n=t*(min k N:ℕ)/2^n := by
    dsimp only [i]
    rw [Nat.cast_sub (min_le_right k N)]
    dsimp only [N]
    push_cast
    field_simp
    ring
  have ej : t-t*(j.val:ℝ)/(2:ℝ)^n=0 := by
    dsimp [j,N];push_cast;field_simp
    ring
  simp only [F,ej,eq,Fin.val_zero,Nat.cast_zero,mul_zero,zero_div,sub_zero] at h
  refine h.trans ?_
  have hc := marked_grid (show 0<t/(2:ℝ)^n by positivity) hu (min k N) (N-min k N) f hf
  rw [Nat.add_sub_of_le (min_le_right k N),
    show (N:ℝ)*(t/(2:ℝ)^n)=t by dsimp [N];push_cast;field_simp] at hc
  exact hc

end UV.AxialBridge
