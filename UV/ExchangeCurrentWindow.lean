import UV.ExchangeGeometry

/-! Lower bound for the transverse Maxwell contraction of the crossed
quadrilateral on a fixed cubic spatial torus of the selected sector plane. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory Set UV.SectorPlane UV.NeutralTipMaxwell
open scoped RealInnerProductSpace
open private center box_geometry from UV.ExchangeGeometry

private theorem physical_patch {y : ExchangeShape} (hy : y∈exchangeWindow) {s : ℝ}
    (hs : 0<s) (small : s≤1) (cost : 72*s≤exp (-4)/8)
    (p : Spatial) (u : Fin 4 → ℝ) (depth : ∀ i,u i∈Icc 0 (2*s^2))
    (shell : 1<‖s^2 • p‖ ∧ ‖s^2 • p‖≤2)
    (near : |⟪s^2 • p,y 0⟫|≤s/4)
    (others : ∀ i : Fin 4,i≠0 → 1/2≤|⟪s^2 • p,exchangeEdges y i⟫|) :
    0<‖p‖ ∧ ‖p‖≤2/s^2 ∧ (exp (-4)/8)*sqrt (s^2)≤
      exchangeEdgeSize p (s • exchangeEdges y 0) (u 0)-
       (exchangeEdgeSize p (s • exchangeEdges y 1) (u 1)+exchangeEdgeSize p (s • exchangeEdges y 2) (u 2)+
        exchangeEdgeSize p (s • exchangeEdges y 3) (u 3)) := by
  have s₂ := sq_pos_of_pos hs
  simp only [norm_smul,Real.norm_of_nonneg s₂.le] at shell
  have hp : 0<‖p‖ := by by_contra! bad; nlinarith [mul_nonpos_of_nonneg_of_nonpos s₂.le bad,shell.1]
  refine ⟨hp,(le_div_iff₀ s₂).mpr (by linarith only [shell.2]),?_⟩
  have xy : |⟪p,s • y 0⟫|≤1/4 := by
    simp only [real_inner_smul_left,real_inner_smul_right,abs_mul,abs_of_nonneg s₂.le,abs_of_pos hs] at near ⊢
    nlinarith only [(le_of_mul_le_mul_left (a:=s) (show s*(s*|⟪p,y 0⟫|) ≤ s*(1/4) by nlinarith only [near]) hs)]
  have first : s/2≤‖transverse p (s • y 0)‖ := by
    have hy₀ := PiLp.norm_apply_le (y 0) (0:Fin 3)
    rw [Real.norm_of_nonneg (by linarith [hy.1])] at hy₀
    have L : 3/4*s ≤ ‖s • y 0‖ := by
      rw [norm_smul,Real.norm_of_nonneg hs.le]; nlinarith only [mul_le_mul_of_nonneg_left (hy.1.le.trans hy₀) hs.le]
    have pp : (1:ℝ)/s^2≤‖p‖ := (div_le_iff₀ s₂).mpr (by linarith only [shell.1])
    have inv : ‖p‖⁻¹≤s^2 := by
      rw [inv_le_comm₀ hp s₂]; simpa only [one_div] using pp
    have dot : |⟪(direction p (norm_pos_iff.mp hp)).val,s • y 0⟫|≤s/4 := by
      rw [direction,real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hp)]
      apply (mul_le_mul inv xy (abs_nonneg _) s₂.le).trans
      nlinarith only [mul_le_mul_of_nonneg_left small hs.le]
    have sq := transverse_sq p (s • y 0) (norm_pos_iff.mp hp)
    have lo := pow_le_pow_left₀ (by positivity : 0≤3/4*s) L 2
    have hi := pow_le_pow_left₀ (abs_nonneg _) dot 2
    rw [sq_abs] at hi
    by_contra! neg
    nlinarith only [sq,lo,hi,sq_nonneg (‖transverse p (s • y 0)‖-s/2),norm_nonneg (transverse p (s • y 0)),hs.le,
      mul_self_lt_mul_self (norm_nonneg (transverse p (s • y 0))) neg]
  have h := exchange_projected_gap (r:=s^2) (a:=1/2) (b:=1/2) (M:=6) s₂ (by norm_num) (by norm_num) p
    (fun i => s • exchangeEdges y i) u (fun i => (depth i).1)
    (by nlinarith only [mul_le_mul_of_nonneg_right (depth 0).2 (norm_nonneg p),shell.2]) xy
    (by rw [sqrt_sq hs.le]; change (1/2)*s≤‖transverse p (s • y 0)‖; linarith only [first])
    (fun i hi => by
      rw [sqrt_sq hs.le]
      refine ⟨?_,?_⟩
      · have e := others i hi
        simp only [real_inner_smul_left,real_inner_smul_right,abs_mul,abs_of_pos hs,abs_of_nonneg s₂.le] at e ⊢
        nlinarith only [e]
      · rw [norm_smul,Real.norm_of_nonneg hs.le]
        nlinarith only [mul_le_mul_of_nonneg_left (exchange_length_bound hy i) hs.le])
    (by rw [sqrt_sq hs.le]; linarith only [cost])
  convert h using 1; ring

/-- All sufficiently small positive depths admit an actual patch of
nonconstant reciprocal modes. Its size and current gap are uniform over the
whole positive-volume shape window and both possible orders of the depths. -/
theorem exchange_physical_patch {d : ℝ} (hd : 0<d) :
    ∃ r₀>0, ∃ A>0, ∀ r∈Ioc (0:ℝ) r₀, ∀ y∈exchangeWindow, ∃ S : Finset OrderedHopWinding,
    A≤(S.card:ℝ)*(sqrt r)^5 ∧ ∀ u : Fin 4→ℝ, (∀ i,u i∈Icc 0 (2*r)) →
    ∀ k∈S, let p:=orderedTorusMomentum (fun _ => d) k
      0<‖p‖ ∧ ‖p‖≤2/r ∧ (exp (-4)/8)*sqrt r≤
      exchangeEdgeSize p (sqrt r • exchangeEdges y 0) (u 0)-
        (exchangeEdgeSize p (sqrt r • exchangeEdges y 1) (u 1)+exchangeEdgeSize p (sqrt r • exchangeEdges y 2) (u 2)+
          exchangeEdgeSize p (sqrt r • exchangeEdges y 3) (u 3)) := by
  let s₀ := min 1 (min ((128*d)⁻¹) (exp (-4)/576))
  have h₀ : 0<s₀ := by dsimp [s₀]; positivity
  let A := ((1/64:ℝ)*(1/4)*(1/64))/(8*d^3)
  refine ⟨s₀^2,sq_pos_of_pos h₀,A,by dsimp [A]; positivity,?_⟩
  intro r hr y hy
  let s := sqrt r
  have hs : 0<s := sqrt_pos.mpr hr.1
  have sq : s^2=r := sq_sqrt hr.1.le
  have le₀ : s≤s₀ := (sqrt_le_iff.mpr ⟨h₀.le,hr.2⟩)
  have small := le₀.trans (min_le_left ..)
  have inv := le₀.trans ((min_le_right ..).trans (min_le_left ..))
  have cost := le₀.trans ((min_le_right ..).trans (min_le_right ..))
  have dx : s*(128*d)≤1 := (le_div_iff₀ (by positivity : 0<128*d)).mp (by simpa only [one_div] using inv)
  have hstep : 2*(r*d)≤s/64 := by
    rw [←sq]; nlinarith only [mul_le_mul_of_nonneg_left dx hs.le]
  obtain ⟨S,hcard,hbox⟩ := sheared_lattice_box (h:=r*d) (w₀:=s/64) (w₁:=1/4) (w₂:=1/64)
    (mul_pos hr.1 hd) hstep (by linarith only [hstep,small]) (by linarith only [hstep,small])
    (5/4) 0 (center (y 0))
  refine ⟨S,?_,?_⟩
  · change A≤(S.card:ℝ)*s^5
    dsimp only [A]
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left (a:=s) ?_ hs
    rw [←sq] at hcard
    nlinarith only [hcard]
  · intro u hu k hk
    let p := orderedTorusMomentum (fun _ => d) k
    obtain ⟨bx,by',bz⟩ := hbox k hk
    have eqn : orderedTorusMomentum (fun _ => r*d) k=s^2 • p := by
      ext i
      change (r*d)*(k i:ℝ)=s^2*(d*(k i:ℝ))
      rw [sq]; ring
    rw [eqn] at bx by' bz
    have g := box_geometry hy hs small (s^2 • p) bx
      ⟨by'.1,by linarith [by'.2]⟩ ⟨bz.1,by linarith [bz.2]⟩
    have phy := physical_patch hy hs small (by linarith only [cost]) p u
      (fun i => by rw [sq]; exact hu i) ⟨g.1,g.2.1⟩ g.2.2.1 g.2.2.2
    simpa only [sq,sqrt_sq hs.le] using phy

end UV.ClosedReturn
