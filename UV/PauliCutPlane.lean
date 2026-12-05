import UV.PauliCutSachs
import UV.PauliCutCoordinates
import UV.PauliCutTwist

/-! Physical unit polarizations, the two-body invariant on the locked
sector plane and both characters of its original vectorial pole shift. -/
noncomputable section
namespace UV.PauliCut
open Matrix Real Filter UV.SectorPlane UV.Carrier
open scoped Matrix RealInnerProductSpace Topology ComplexConjugate

theorem rest_pair_plane (n : UnitVector Spatial) {m E P : ℝ} (hm : 0<m) (hE : m≤E)
    (hp : P^2=E^2-m^2) :
    let p : RestShell.Momentum := (E,P • n.val)
    let k : RestShell.Momentum := (E,-(P • n.val))
    RestShell.dot p p=m^2 ∧ RestShell.dot k k=m^2 ∧ p.1>0 ∧ k.1>0 ∧
    RestShell.dot (p+k) (p+k)=4*E^2 := by
  dsimp only
  have norm : ‖P • n.val‖^2=P^2 := by simp [norm_smul,n.property,Real.norm_eq_abs]
  simp only [RestShell.dot,real_inner_self_eq_norm_sq,norm_neg,norm,Prod.fst_add,Prod.snd_add,
    add_neg_cancel,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero]
  exact ⟨by linarith [sq E],by linarith [sq E],hm.trans_le hE,hm.trans_le hE,by ring⟩

/-- The actual spin row seen by a unit spatial photon polarization. -/
def probeRow (x : ℝ) (f k : ℂ) (u : UnitVector Spatial) : Two :=
  ∑ i : Fin 3, (u.val i:ℂ) • row (large x) (small x)
    (current i f (((1/x:ℝ):ℂ)*k) 0)

private theorem three_intensities (a b c : ℂ) :
    intensity (a • pauli 0 + b • pauli 1 + c • pauli 2)=
      Complex.normSq a+Complex.normSq b+Complex.normSq c := by
  norm_num [intensity,pauli,Fin.sum_univ_succ,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,
    Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring

theorem unit_polarization {x : ℝ} (hx : 0<x) (hx' : x≤1) (f k : ℂ) (u : UnitVector Spatial) :
    intensity (probeRow x f k u) =
      (1-(u.val 2)^2)*Complex.normSq (f+k) +
        (u.val 2)^2*Complex.normSq ((x:ℂ)*f+((1/x:ℝ):ℂ)*k) := by
  have prod : (x:ℂ)*((1/x:ℝ):ℂ)=1 := by push_cast; field_simp [show (x:ℂ)≠0 by exact_mod_cast hx.ne']
  have length : (u.val 0)^2+(u.val 1)^2+(u.val 2)^2=1 := by
    have h := EuclideanSpace.norm_sq_eq u.val
    rw [u.property,one_pow] at h
    simpa [Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc] using h.symm
  have three (v : Fin 3 → Two) : (∑ i,v i)=v 0+v 1+v 2 := by simp [Fin.sum_univ_succ,add_assoc]
  have red (i : Fin 3) : row (large x) (small x) (current i f (((1/x:ℝ):ℂ)*k) 0) =
      (if i=2 then (x:ℂ)*f+((1/x:ℝ):ℂ)*k else f+k) • pauli i := by
    rw [resolved_current hx.le hx']
    simp only [mul_zero,ite_self,zero_smul,add_zero,←mul_assoc (x:ℂ),prod,one_mul]
  unfold probeRow
  simp_rw [red]
  rw [three]
  simp only [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,if_false,if_true,smul_smul]
  rw [three_intensities]
  simp only [Complex.normSq_mul,Complex.normSq_ofReal,←sq]
  linear_combination (Complex.normSq (f+k))*length

/-- An actual transverse orthonormal pair in an arbitrary physical beam
frame gives the magnetic and electric angular weights in the manuscript. -/
theorem sachs_angular {m E : ℝ} (hm : 0<m) (he : m≤E) (f k : ℂ)
    (T : OrthonormalBasis (Fin 3) ℝ Spatial) :
    let x := m/E
    let z := T 2 2
    let τ := E^2/m^2
    intensity (probeRow x f k ⟨T 0,T.orthonormal.norm_eq_one 0⟩) +
    intensity (probeRow x f k ⟨T 1,T.orthonormal.norm_eq_one 1⟩) =
      (1+z^2)*Complex.normSq (f+k)+(1-z^2)/τ*Complex.normSq (f+(τ:ℂ)*k) := by
  intro x z τ
  have ep := hm.trans_le he
  have hx : 0<x := div_pos hm ep
  have h₁ : x≤1 := (div_le_one ep).mpr he
  have cols : (T 0 2)^2+(T 1 2)^2+z^2=1 := by
    have h := T.sum_sq_inner_right (EuclideanSpace.single (2:Fin 3) 1)
    simpa [z,Fin.sum_univ_succ,EuclideanSpace.inner_single_right,EuclideanSpace.norm_single,add_assoc] using h
  have rel : (x:ℂ)*(τ:ℂ)=((1/x:ℝ):ℂ) := by
    dsimp [x,τ]; push_cast; field_simp
  have xsq : x^2=1/τ := by dsimp [x,τ]; field_simp
  have amp : Complex.normSq ((x:ℂ)*f+((1/x:ℝ):ℂ)*k) = (1/τ)*Complex.normSq (f+(τ:ℂ)*k) := by
    rw [←rel,mul_assoc,←mul_add,Complex.normSq_mul,Complex.normSq_ofReal,←sq,xsq]
  rw [unit_polarization hx h₁,unit_polarization hx h₁,amp]
  dsimp only
  linear_combination ((1/τ)*Complex.normSq (f+(τ:ℂ)*k)-Complex.normSq (f+k))*cols

/-- The scalar jet appearing in the rectangular Hessian has the same
limits through both characters of the fixed carrier at every real shell
argument. The spin amplitudes on a cut can have separate rim values. -/
theorem rectangular_pole_jets {V ι : Type*} [NormedAddCommGroup V] (diamond : Plane V)
    (ε : Evolution) (s L : ℝ) {l : Filter ι} (height : ι → Height)
    (h : Tendsto (fun i => (height i:ℝ)) l (𝓝 0)) :
    let f := RestShell.squaredMark L
    let z := fun i => quotientCharacterEquiv (diamond.poleDenominator ε (height i) s)
    ∀ g∈({f,deriv f,deriv (deriv f)} : Set (ℂ→ℂ)),
      Tendsto (fun i => g (z i).1) l (𝓝 (g s)) ∧ Tendsto (fun i => g (z i).2) l (𝓝 (g s)) := by
  intro f z g hg
  have df := RestShell.squaredMark_entire L
  have ddf : Differentiable ℂ (deriv f) := fun x => (df.analyticAt x).deriv.differentiableAt
  have c : Continuous g := by
    rcases hg with rfl|rfl|hg
    · exact df.continuous
    · exact ddf.continuous
    · rw [Set.mem_singleton_iff.mp hg]
      exact (show Differentiable ℂ (deriv (deriv f)) from fun x => (ddf.analyticAt x).deriv.differentiableAt).continuous
  have axis : Continuous (fun a : ℝ => (s:ℂ)+Complex.I*((diamond.eta ε*a:ℝ):ℂ)) := by fun_prop
  have first : Tendsto (fun i => (z i).1) l (𝓝 (s:ℂ)) := by
    simpa [z,Plane.poleDenominator,directed,Function.comp_def] using (axis.tendsto 0).comp h
  have second : Tendsto (fun i => (z i).2) l (𝓝 (s:ℂ)) := by
    simpa [z,Plane.poleDenominator,directed,Function.comp_def] using
      (Complex.continuous_conj.tendsto (s:ℂ)).comp first
  exact ⟨(c.tendsto _).comp first,(c.tendsto _).comp second⟩

end UV.PauliCut
