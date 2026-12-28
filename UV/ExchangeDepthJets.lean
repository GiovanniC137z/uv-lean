import UV.ExchangeDepthLimit

/-! One-sided finite Taylor data in the electric variable x = e². Each successive quotient has a continuous extension on the right at the origin. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

/-- A recursive Peano expansion. The last coefficient is the right limit of the
last quotient, so no derivatives away from zero are required. -/
def Peano : ℕ → (ℝ→ℝ) → Prop
  | 0,F => Tendsto F (𝓝[>] 0) (𝓝 (F 0))
  | n+1,F => ∃ G,Peano n G ∧ ∀ x,0≤x → F x=F 0+x*G x

variable {F G : ℝ→ℝ}

theorem peano_right {n : ℕ} (h : Peano n F) : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
  induction n generalizing F with
  | zero => exact h
  | succ n ih =>
    obtain ⟨G,t,p⟩ := h
    have a : Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have s : Tendsto (fun x => F 0+x*G x) (𝓝[>] 0) (𝓝 (F 0)) := by
      simpa using (a.mul (ih t)).const_add (F 0)
    apply s.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (p x (show 0<x from hx).le).symm

theorem peano_neg {n : ℕ} (h : Peano n F) : Peano n (fun x => -F x) := by
  induction n generalizing F with
  | zero => exact (peano_right h).neg
  | succ n ih =>
    obtain ⟨G,t,p⟩ := h
    refine ⟨_,ih t,fun x hx => ?_⟩
    change -F x= -F 0+x*(-G x)
    rw [p x hx]
    ring

theorem fd_product (p : ∀ x,0≤x → F x=F 0+x*G x) {a : ℝ} (ha : 0<a)
    (n k : ℕ) :
    fd a F (n+1) (k*a) =
      (k:ℝ)*fd a G n (k*a) - ((k:ℝ)+n+1)*fd a G n ((k+1:ℝ)*a) := by
  induction n generalizing k with
  | zero =>
    simp only [fd,Nat.cast_zero,add_zero]
    rw [p (k*a) (by positivity),p (k*a+a) (by positivity),add_mul (k:ℝ) 1,one_mul]
    field_simp
    ring
  | succ n ih =>
    change (fd a F (n+1) (k*a)-fd a F (n+1) (k*a+a))/a=
      (k:ℝ)*fd a G (n+1) (k*a) - ((k:ℝ)+((n+1:ℕ):ℝ)+1)*fd a G (n+1) ((k+1:ℝ)*a)
    rw [show (k:ℝ)*a+a=((k+1:ℕ):ℝ)*a by push_cast;ring,ih,ih]
    push_cast
    simp only [fd,add_mul,one_mul]
    ring

theorem peano_fd {n : ℕ} (h : Peano n F) (k : ℕ) :
    ∃ y : ℝ, Tendsto (fun a => fd a F n (k*a)) (𝓝[>] 0) (𝓝 y) := by
  induction n generalizing F k with
  | zero =>
    refine ⟨F 0,?_⟩
    cases k with
    | zero => simp [fd]
    | succ k =>
      have t : Tendsto (fun a : ℝ => ((k+1:ℕ):ℝ)*a) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · have c : Continuous (fun a : ℝ => ((k+1:ℕ):ℝ)*a) := by fun_prop
          simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
        · filter_upwards [self_mem_nhdsWithin] with a ha
          exact mul_pos (by positivity) (show 0<a from ha)
      exact (peano_right h).comp t
  | succ n ih =>
    obtain ⟨G,t,p⟩ := h
    obtain ⟨u,hu⟩ := ih t k
    obtain ⟨v,hv⟩ := ih t (k+1)
    refine ⟨_,((hu.const_mul (k:ℝ)).sub (hv.const_mul ((k:ℝ)+n+1))).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [fd_product p (show 0<a from ha)]
    push_cast <;> rfl

theorem no_jet {n : ℕ} (bad : Tendsto (fun a=>fd a F n 0) (𝓝[>] 0) atBot) :
    ¬Peano n F := by
  intro h
  obtain ⟨x,t⟩ := peano_fd h 0
  simp only [Nat.cast_zero,zero_mul] at t
  obtain ⟨a,p,q⟩ := ((t.eventually (lt_mem_nhds (show x-1<x by linarith))).and
    (bad.eventually (eventually_le_atBot (x-1)))).exists
  exact (not_lt_of_ge q) p

theorem fd_congr (p : ∀ x,0≤x → F x=G x) {a : ℝ} (ha : 0<a)
    (n : ℕ) {x : ℝ} (hx : 0≤x) : fd a F n x=fd a G n x := by
  induction n generalizing x with
  | zero => exact p x hx
  | succ n ih => simp only [fd,ih hx,ih (add_nonneg hx ha.le)]

theorem prefactor {n : ℕ} (p : ∀ x,0≤x → F x= -(x*G x))
    (c : Tendsto G (𝓝[>] 0) (𝓝 (G 0)))
    (bad : Tendsto (fun a=>fd a G n 0) (𝓝[>] 0) atBot) :
    ¬Peano (n+1) F := by
  intro h
  obtain ⟨H,k,e⟩ := peano_neg h
  have z : F 0=0 := by simpa using p 0 le_rfl
  have m (x : ℝ) (hx : 0<x) : H x=G x := by
    have u : -F x = -F 0+x*H x := e x hx.le
    rw [z,p x hx.le,neg_neg,neg_zero,zero_add] at u
    exact mul_left_cancel₀ hx.ne' u.symm
  have t : H 0=G 0 := tendsto_nhds_unique
    ((peano_right k).congr' (show H =ᶠ[𝓝[>] 0] G from
      eventually_of_mem self_mem_nhdsWithin fun x hx => m x hx)) c
  refine no_jet (F:=H) (n:=n) (bad.congr' ?_) k
  filter_upwards [self_mem_nhdsWithin] with a ha
  apply Eq.symm
  refine fd_congr (F:=H) (G:=G) ?_ (show 0<a from ha) n le_rfl
  intro x hx
  rcases hx.eq_or_lt with rfl|u
  · exact t
  · exact m x u

end UV.BandExchange
