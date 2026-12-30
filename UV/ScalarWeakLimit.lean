import UV.ScalarMultiplierDomain

/-! A maximal common domain for a linear boundary extraction. Require actual integrals eventually. A nonintegrable zero totalization cannot produce a boundary. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate
open UV.Carrier
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E]


abbrev RawProbe := MassiveMomentum → ℂ

def WeakValue (W : Height → RawProbe) (f : RawProbe) (z : ℂ) : Prop :=
  (∀ᶠ h in poleBoundaryHeights, Integrable (fun q => f q * W h q)) ∧
  Tendsto (fun h => ∫ q, f q * W h q) poleBoundaryHeights (𝓝 z)

namespace WeakValue
variable {W : Height → RawProbe} {f g : RawProbe} {z w : ℂ}

theorem zero (W : Height → RawProbe) : WeakValue W 0 0 := by
  simp [WeakValue]
  exact tendsto_const_nhds

theorem unique (a : WeakValue W f z) (b : WeakValue W f w) : z=w := by
  letI := pole_boundary_heights_neBot
  exact tendsto_nhds_unique a.2 b.2

theorem congr (a : WeakValue W f z) (e : f=ᵐ[volume] g) : WeakValue W g z := by
  have he (h) : (fun q => f q * W h q) =ᵐ[volume] (fun q => g q * W h q) :=
    e.mono fun q hq => congrArg (· * W h q) hq
  exact ⟨a.1.mono fun h hh => hh.congr (he h),a.2.congr (fun h => integral_congr_ae (he h))⟩

theorem add (a : WeakValue W f z) (b : WeakValue W g w) : WeakValue W (f+g) (z+w) := by
  simp only [WeakValue,Pi.add_apply,add_mul]
  constructor
  · filter_upwards [a.1,b.1] with h ha hb
    exact ha.add hb
  apply (a.2.add b.2).congr'
  filter_upwards [a.1,b.1] with h ha hb
  exact (integral_add ha hb).symm

theorem smul (a : WeakValue W f z) (c : ℂ) : WeakValue W (c • f) (c*z) := by
  simp only [WeakValue,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  exact ⟨a.1.mono fun _ hh => hh.const_mul c,a.2.const_mul _⟩

end WeakValue

theorem axis_twice (f : RawProbe) : runningAxialTest (runningAxialTest f) =ᵐ[volume] f := by
  filter_upwards [real_axial_nonzero_ae] with q hq
  have he : (axialSign q.1 : ℂ)^2 = 1 := by
    exact_mod_cast (show (axialSign q.1)^2 = 1 by rw [← sq_abs, axialSign_abs hq, one_pow])
  simp [runningAxialTest,←mul_assoc,←pow_two,he]

def probeDomain (W : Height → RawProbe) : Submodule ℂ RawProbe where
  carrier := { f | ∃ z, WeakValue W f z }
  zero_mem' := ⟨0,WeakValue.zero W⟩
  add_mem' := by rintro f g ⟨z,a⟩ ⟨w,b⟩; exact ⟨z+w,a.add b⟩
  smul_mem' := by rintro c _ ⟨z,a⟩; exact ⟨c*z,a.smul c⟩

def axialAction : RawProbe →ₗ[ℂ] RawProbe where
  toFun := runningAxialTest
  map_add' := by intro f g; ext1 q; simp [runningAxialTest,mul_add]
  map_smul' := by intro c f; ext1 q; simp [runningAxialTest,mul_left_comm]

def jointDomain (W : Height → RawProbe) := probeDomain W ⊓ (probeDomain W).comap axialAction

theorem jointDomain_preserved {W : Height → RawProbe} {f : RawProbe} (hf : f ∈ jointDomain W) :
    runningAxialTest f ∈ jointDomain W := by
  obtain ⟨z,a⟩ := hf.1
  exact ⟨hf.2,z,a.congr (axis_twice f).symm⟩

theorem jointDomain_greatest {W : Height → RawProbe} (V : Submodule ℂ RawProbe)
    (hv : V ≤ probeDomain W) (h : ∀ f ∈ V, runningAxialTest f ∈ V) : V ≤ jointDomain W :=
  fun f hf => ⟨hv hf,hv (h f hf)⟩

end UV.SectorPlane
