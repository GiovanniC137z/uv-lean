import UV.ThermalPairPhotonFourier
import UV.ThermalPairInteractionFibers

/-! Separation of the joint occupation matrix elements of the actual
real magnetic interaction. The same matter current acts in every photon
slice, and both factors use the corresponding part of the free heat. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real Smeared Smeared.Interaction

abbrev PhotonOccupation := MaxwellMode →₀ ℕ
abbrev ChargedOccupation := Finset PairFermionMode

/-- Equality of the occupation coordinates of a separable vector. The
two factors are embedded in the same physical Hilbert space by taking
the photon and matter vacuum, respectively. -/
def Separable (v x : MatterOccupation) (y : Core) : Prop :=
  ∀ (S : ChargedOccupation) (n : PhotonOccupation), v (S,n)=x (S,0)*y.val (∅,n)

def Separates (W X : CARTrace.Op) (Y : Op) : Prop :=
  ∀ (v x : MatterOccupation) (y : Core), Separable v x y → Separable (W v) (X x) (Y y)

theorem separates_one : Separates 1 1 1 := by
  intro v x y h
  exact h

theorem separates_mul {W X U V : CARTrace.Op} {Y Z : Op}
    (h₁ : Separates W X Y) (h₂ : Separates U V Z) :
    Separates (W*U) (X*V) (Y*Z) :=
  fun v x y h => h₁ _ _ _ (h₂ v x y h)

theorem ket_separable (S : ChargedOccupation) (n : PhotonOccupation) :
    Separable (CARTrace.ket (S,n)) (CARTrace.ket (S,0)) (ket (∅,n)) := by
  intro T p
  change (ket (S,n) : MatterOccupation) (T,p) =
    (ket (S,0) : MatterOccupation) (T,0)*(ket (∅,n):MatterOccupation) (∅,p)
  simp only [ket_coord,Prod.mk.injEq,and_true,true_and]
  by_cases h₁ : T=S <;> by_cases h₂ : p=n <;> simp [h₁,h₂]

private theorem energy_split (d m : ℝ) (S : ChargedOccupation) (n : PhotonOccupation) :
    physicalFreeEnergy d m (S,n)=physicalFreeEnergy d m (S,0)+physicalFreeEnergy d m (∅,n) := by
  have hm : matterEnergy d m ((∅:ChargedOccupation),n)=0 := by
    have h : (Finsupp.indicator (∅:ChargedOccupation) (fun _ _ => (1:ℕ)))=0 := by
      ext i
      simp [Finsupp.indicator_apply]
    simp [matterEnergy,h]
  have hp : photonEnergy d (S,(0:PhotonOccupation))=0 := by
    simp [photonEnergy]
  dsimp only [physicalFreeEnergy] at ⊢
  rw [hm,hp,zero_add,add_zero]
  rfl

theorem boltzmann_split (s d m : ℝ) (S : ChargedOccupation) (n : PhotonOccupation) :
    CARTrace.boltzmann s d m (S,n)=
      CARTrace.boltzmann s d m (S,0)*CARTrace.boltzmann s d m (∅,n) := by
  unfold CARTrace.boltzmann
  rw [energy_split,←exp_add]
  congr 1
  ring

theorem heat_separates {s : ℝ} (hs : 0≤s) (d m : ℝ) :
    Separates (CARTrace.freeHeat hs d m) (CARTrace.freeHeat hs d m) (freeHeat hs d m) := by
  intro v x y h S n
  rw [CARTrace.freeHeat_apply,CARTrace.freeHeat_apply,freeHeat_apply,h S n,boltzmann_split,Complex.ofReal_mul]
  ring

/-- After a positive heat interval, the true projected mode interaction
on any joint vector factors on separable inputs. The self-adjoint
current is the real-standing-mode case, where the two photon rows have
the same current coefficient. -/
theorem physical_mode_separates {s d : ℝ} (hs : 0≤s) (hd : 0<d) (m r g : ℝ)
    (j : MaxwellMode) (J : MaxwellMode → CARTrace.Op)
    (hJ : Fiber (J j)) (hself : (J j).adjoint=J j)
    (A : CARTrace.Op) (hA : ∀ v : MatterOccupation, ∃ hv : CARTrace.freeHeat hs d m v∈domain d,
      A v = term hd r g J ⟨CARTrace.freeHeat hs d m v,hv⟩ j) :
    Separates A (((g:ℂ) • J j)*CARTrace.freeHeat hs d m)
      (magneticReadout hd r j*freeHeat hs d m) := by
  intro v x y h S n
  obtain ⟨hv,eq⟩ := hA v
  let V : domain d := ⟨CARTrace.freeHeat hs d m v,hv⟩
  let X := CARTrace.freeHeat hs d m x
  let Y := freeHeat hs d m y
  have f : Separable V.val X Y := heat_separates hs d m v x y h
  let C := creation hd V.val V.property j
  let D := photonAnnihilationRow hd V.val V.property j
  have ec : ∀ T, C (T,n)=(creator hd j Y).val (∅,n)*X (T,0) := by
    intro T
    rw [creator_coord]
    change (sqrt (n j:ℝ):ℂ)*V.val (T,(lower j (T,n)).2)=
      (sqrt (n j:ℝ):ℂ)*Y.val (∅,(lower j (∅,n)).2)*X (T,0)
    rw [f]
    dsimp only [lower]
    ring
  have ed : ∀ T, D (T,n)=(annihilator hd j Y).val (∅,n)*X (T,0) := by
    intro T
    rw [annihilator_coord]
    change (sqrt ((n j:ℝ)+1):ℂ)*V.val (T,(raise j (T,n)).2)=
      (sqrt ((n j:ℝ)+1):ℂ)*Y.val (∅,(raise j (∅,n)).2)*X (T,0)
    rw [f]
    dsimp only [raise]
    ring
  change A v (S,n)=((g:ℂ)*J j X (S,0))*(magneticReadout hd r j Y).val (∅,n)
  rw [eq,term,hself,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_add,Pi.add_apply]
  change ((g/sqrt 2*exp (-r*photonFrequency d j)*sqrt (photonFrequency d j):ℝ):ℂ)*
      (J j C (S,n)+J j D (S,n))=_
  rw [hJ C X n 0 _ ec S,hJ D X n 0 _ ed S]
  simp only [magneticReadout,LinearMap.smul_apply,LinearMap.add_apply,Submodule.coe_smul,Submodule.coe_add,
    lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  have scalar : g/sqrt 2*exp (-r*photonFrequency d j)*sqrt (photonFrequency d j)=
      g*magneticAmplitude d r j := by unfold magneticAmplitude; ring
  rw [scalar,Complex.ofReal_mul]
  ring

/-- The leading free heat interval lets one take the joint trace of a
separated word by two absolutely convergent scalar occupation sums. -/
theorem trace_factor {s d m : ℝ} (hs : 0<s) (hd : 0<d) (hm : 0<m)
    (W X : CARTrace.Op) (Y : Op) (h : Separates W X Y)
    (hY : Summable (fun n : PhotonOccupation =>
      ‖(freeHeat hs.le d m (Y (ket (∅,n)))).val (∅,n)‖)) :
    let A := CARTrace.freeHeat hs.le d m
    let f := fun S : ChargedOccupation => ((A*X) (CARTrace.ket (S,0))) (S,0)
    let g := fun n : PhotonOccupation => ((freeHeat hs.le d m*Y) (ket (∅,n))).val (∅,n)
    Summable (fun z : JointOccupation => ‖((A*W) (CARTrace.ket z)) z‖) ∧
      (∑' z : JointOccupation, ((A*W) (CARTrace.ket z)) z)=(∑' S,f S)*(∑' n,g n) := by
  intro A f g
  have sf : Summable (fun S => ‖f S‖) := by
    have injective : Function.Injective (fun S : ChargedOccupation => ((S,0):JointOccupation)) :=
      fun _ _ eq => congrArg Prod.fst eq
    have sb := (CARTrace.boltzmann_summable hs hd hm).comp_injective injective
    apply (sb.mul_right ‖X‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro S
    change ‖(CARTrace.boltzmann s d m (S,0):ℂ)*X (CARTrace.ket (S,0)) (S,0)‖ ≤
      CARTrace.boltzmann s d m (S,0)*‖X‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤CARTrace.boltzmann s d m (S,0) from (exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (lp.norm_apply_le_norm (by norm_num) _ _).trans
      ((X.le_opNorm _).trans_eq (by simp [CARTrace.ket,lp.norm_single]))
  have eq (z : JointOccupation) :
      ((A*W) (CARTrace.ket z)) z=f z.1*g z.2 :=
    separates_mul (heat_separates hs.le d m) h _ _ _ (ket_separable z.1 z.2) z.1 z.2
  simp only [eq]
  exact ⟨(summable_mul_of_summable_norm sf hY).norm,(tsum_mul_tsum_of_summable_norm sf hY).symm⟩

end UV.ThermalPair.PhotonTrace
