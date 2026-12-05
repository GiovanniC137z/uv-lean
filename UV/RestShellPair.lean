import UV.RestShellKinematics

/-! A pair at rest and a charged leg at rest define different hyperplanes.
The mass-dependent dilation of the pair's shell displacement gives exactly
the same invariant readout. -/
noncomputable section
namespace UV.RestShell
open Real UV.SectorPlane
open scoped RealInnerProductSpace

theorem readout_invariant (T : Spatial →ₗᵢ[ℝ] BallSpace) (L : ℝ) (u : Velocity) (q : Momentum) :
    readout T L u q=DiracTransfer.ballMark (L*sqrt ((dot q u.val)^2-dot q q)) := by
  rw [readout_radial,←spatialPart_norm,Real.sqrt_sq (norm_nonneg _)]

theorem transported_readout (T T' : Spatial →ₗᵢ[ℝ] BallSpace)
    (A : Momentum →ₗ[ℝ] Momentum) (preserves : ∀ p q, dot (A p) (A q)=dot p q)
    (u v : Velocity) (hu : v.val=A u.val) (q : Momentum) (L : ℝ) :
    readout T' L v (A q)=readout T L u q := by
  rw [readout_invariant,readout_invariant,hu,preserves,preserves]

private theorem shell_pair_lower {m : ℝ} (hm : 0<m) (p k : Momentum)
    (hp : dot p p=m^2) (hk : dot k k=m^2) (ht : 0<p.1) (ht' : 0<k.1) :
    m^2≤dot p k := by
  rw [dot_self,shellSquare] at hp hk
  have sp : p.1^2=m^2+‖p.2‖^2 := by linarith
  have sk : k.1^2=m^2+‖k.2‖^2 := by linarith
  have prod : m^2+‖p.2‖*‖k.2‖ ≤ p.1*k.1 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sp,sk]
    nlinarith only [sq_nonneg (m*(‖p.2‖-‖k.2‖))]
  dsimp [dot]
  linarith [real_inner_le_norm p.2 k.2]

/-- On the two positive-energy mass shells the Wick argument is on
the physical ray and the routed midpoint has zero contraction with Q. -/
theorem massive_routing (p k : Momentum) {m : ℝ} (hm : 0<m)
    (hp : dot p p=m^2) (hk : dot k k=m^2) (ht : 0<p.1) (ht' : 0<k.1) :
    (dot (k-p) (k-p)≤0 ∧ dot ((1/2:ℝ) • (k+p)) (k-p)=0) ∧
    (4*m^2≤dot (k+p) (k+p) ∧ dot ((1/2:ℝ) • (k-p)) (k+p)=0) := by
  have lower := shell_pair_lower hm p k hp hk ht ht'
  simp only [dot_smul,dot_add,dot_sub,dot_add_right,dot_sub_right,hp,hk,dot_comm k p]
  constructor <;> constructor <;> linarith

def total (p k : Momentum) := p+k
def relative (p k : Momentum) := (1/2:ℝ) • (p-k)
def gram (p q : Momentum) := (dot p q)^2-dot p p*dot q q

theorem pair_rest_readout (T : Spatial →ₗᵢ[ℝ] BallSpace) {L m : ℝ} (hm : 0<m)
    (p k : Momentum) (hp : dot p p=m^2) (hk : dot k k=m^2) (ht : 0<p.1) (ht' : 0<k.1) :
    let Q := total p k
    let P := relative p k
    let S := dot Q Q
    let G := gram P Q
    4*m^2≤S ∧ dot P Q=0 ∧ G=S*(S/4-m^2) ∧
    ∃ v : Velocity, v.val=(sqrt S)⁻¹ • Q ∧
      readout T (L*sqrt S/m) v P=DiracTransfer.ballMark (L/m*sqrt G) ∧
      (DiracTransfer.ballMark (L/m*sqrt G) : ℂ)=chargedFactor L m (S/(4*m^2)) := by
  intro Q P S G
  have hs : S=2*m^2+2*dot p k := by
    dsimp only [S,Q,total]
    simp only [dot_add,dot_add_right,hp,hk,dot_comm k p]; ring
  have lower : 4*m^2≤S := by linarith [shell_pair_lower hm p k hp hk ht ht']
  have sPos : 0<S := lt_of_lt_of_le (by positivity) lower
  have orth : dot P Q=0 := by
    dsimp only [P,Q,relative,total]
    simp only [dot_smul,dot_sub,dot_add_right,hp,hk,dot_comm k p]; ring
  have pp : dot P P=m^2-S/4 := by
    dsimp only [P,relative]
    simp only [dot_smul,dot_smul_right,dot_sub,dot_sub_right,hp,hk,dot_comm k p,hs]; ring
  have gEq : G=S*(S/4-m^2) := by
    dsimp only [G,gram]; rw [orth,pp]; change 0^2-(m^2-S/4)*S=_; ring
  let v : Velocity := velocity Q (sqrt_pos.mpr sPos) (sq_sqrt sPos.le).symm (add_pos ht ht')
  have hv : v.val=(sqrt S)⁻¹ • Q := rfl
  have rest : ‖spatialPart v P‖^2=S/4-m^2 := by
    rw [spatialPart_norm,hv,dot_smul_right,orth,pp]; ring
  have rad : sqrt G = sqrt S*‖spatialPart v P‖ := by
    rw [gEq,Real.sqrt_mul sPos.le,←rest,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨lower,orth,gEq,v,hv,?_,?_⟩
  · rw [readout_radial,rad]
    congr 2; ring
  · let τ := S/(4*m^2)
    have hf : G = (2*m^2)^2*(τ*(τ-1)) := by rw [gEq]; dsimp [τ]; field_simp; ring
    have hτ : 0≤τ*(τ-1) := by
      have h1 : 1≤τ := (le_div_iff₀ (by positivity)).mpr (by simpa using lower)
      exact mul_nonneg (zero_le_one.trans h1) (sub_nonneg.mpr h1)
    change (DiracTransfer.ballMark (L/m*sqrt G) : ℂ)=(DiracTransfer.ballMark (2*L*m*sqrt (τ*(τ-1))) : ℂ)
    rw [hf, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤2*m^2)]
    congr 2; field_simp

end UV.RestShell
