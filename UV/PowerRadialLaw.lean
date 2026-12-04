import UV.PowerRadialFriedrichs
import UV.HeatLinkNormalizedGraph

/-! The common radial input is the normalized lowest state of the
charged Friedrichs operator. Its profile does not depend on a graph,
a momentum cutoff, the carrier volume or the electric coupling. -/
noncomputable section
open MeasureTheory Real Set Filter UV.WeightedRadial UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology
namespace UV.HeatLinkGround

abbrev Charge := UV.ChargedBridge.AngularCharge
def charge (J : Charge) := |((J:ℤ):ℝ)|

theorem charge_ge_one (J : Charge) : 1≤charge J := by
  have h : 1≤|(J:ℤ)| := by have := abs_pos.mpr J.property; omega
  unfold charge
  exact_mod_cast h

variable {d : ℝ} (hd : 1<d) (J : Charge)

abbrev green := weightedGreenOperator (powerProfile d) (profile_regular hd).1 (profile_regular hd).2.2.1
  (zero_lt_one.trans_le (charge_ge_one J)) zero_le_one (profile_regular hd).2.2.2
abbrev hamiltonian := weightedRadialOperator (powerProfile d) (profile_regular hd).1 (profile_regular hd).2.1
  (profile_regular hd).2.2.1 (zero_lt_one.trans_le (charge_ge_one J)) zero_le_one (profile_regular hd).2.2.2

structure Ground where
  u : ℝ→ℝ
  gradient : ℝ→ℝ
  continuous : Continuous u
  zero : u 0=0
  outer : u 1=0
  positive : ∀ r∈Ioo (0:ℝ) 1, 0<u r
  normalized : (∫ r,u r^2 ∂radialMeasure)=1
  first : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt u (gradient r) r
  second : ∀ r∈Ioo (0:ℝ) 1, HasDerivAt gradient ((potential d (charge J) r-‖green hd J‖⁻¹)*u r) r
  state : (hamiltonian hd J).domain
  representative : ∀ᵐ r ∂radialMeasure, (state:RealRadialL2) r=u r
  eigen : hamiltonian hd J state=‖green hd J‖⁻¹ • (state:RealRadialL2)
  least : ∀ w : (hamiltonian hd J).domain, ‖green hd J‖⁻¹*‖(w:RealRadialL2)‖^2 ≤ inner ℝ (hamiltonian hd J w) (w:RealRadialL2)

theorem ground_exists : Nonempty (Ground hd J) := by
  have hr := profile_regular hd
  obtain ⟨ψ,η,hC,_,h1,hp,_,dψ,dη,⟨w,hw,he,hrep⟩,low⟩ := positive_ground_flux
    (powerProfile d) hr.1 hr.2.2.1 (zero_lt_one.trans_le (charge_ge_one J)) zero_le_one hr.2.2.2 hr.2.1 (power_clock_tip hd)
  let u := unitaryMode d ψ
  have half : 0<d/2 := by linarith
  have rep : ∀ᵐ r ∂radialMeasure, (w:RealRadialL2) r=u r := by
    filter_upwards [hrep,ae_restrict_mem measurableSet_Ioc] with r h hr
    rw [h,powerProfile,sqrt_eq_rpow,←rpow_mul hr.1.le]
    unfold u unitaryMode
    congr 2
    ring
  refine ⟨⟨u,unitarySlope d ψ η,(continuous_rpow_const half.le).mul hC,?_,?_,
    fun r h => mul_pos (rpow_pos_of_pos h.1 _) (hp r h),?_,
    fun r h => (unitary_equation d (charge J) _ ψ η dψ dη r h).1,
    fun r h => (unitary_equation d (charge J) _ ψ η dψ dη r h).2,w,rep,he,low⟩⟩
  · simp [u,unitaryMode,zero_rpow half.ne']
  · simp [u,unitaryMode,h1]
  · simpa only [hw,one_pow] using radial_norm (w:RealRadialL2) u rep

def lowest : Ground hd J := (ground_exists hd J).some

/-- The form uses the same spectral eigenbasis as the Green operator
whose inverse acts on the ground state. -/
theorem ground_form :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι→ℝ),
      (∀ i, green hd J (b i)=e i • b i) ∧
      (UV.PositiveInverseForm.testPairs b e (weightedTestEmbedding (powerProfile d) (profile_regular hd).1)).topologicalClosure =
        UV.PositiveInverseForm.formGraph b e := by
  obtain ⟨ι,b,e,he⟩ := weightedGreen_eigenbasis (powerProfile d) (profile_regular hd).1
    (profile_regular hd).2.2.1 (zero_lt_one.trans_le (charge_ge_one J)) zero_le_one (profile_regular hd).2.2.2
  exact ⟨ι,b,e,he,power_friedrichs hd (charge_ge_one J) b e he⟩

theorem lowest_density :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      let profile := r^d*exp (-(2*charge J/(d-1))*r^(-(d-1)))
      a*profile≤(lowest hd J).u r^2 ∧ (lowest hd J).u r^2≤b*profile :=
  let s := lowest hd J
  angular_ground_density hd (zero_lt_one.trans_le (charge_ge_one J)) s.u s.gradient
    s.continuous.continuousOn s.zero s.positive s.first s.second

end UV.HeatLinkGround
