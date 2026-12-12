import UV.WilsonSmoothAverage
import UV.WilsonChargeElectricTaylor

/-! Smoothness and exact graph coefficients of the physical Wilson
partition and its normalized probe minor. The same law, determinant
and inverse are used for every electric order and probe. -/
noncomputable section
namespace UV.WilsonCharge.Bare
open Classical Finset MeasureTheory Filter UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology
open private UV.WilsonCharge.prepared_source_orders UV.WilsonCharge.ofReal_orders
  from UV.WilsonChargePreparedProbeOrders

abbrev Weight := ℝ→PreparedSample→ℝ
abbrev Propagator := ℝ→PreparedSample→ChargedSpace→L[ℂ]ChargedSpace

def physical {m w : ℝ} (hm : 0<m) (hw : 0≤w) (L : Law) (W : Weight) (S : Propagator) :=
  ∀ e y, ‖S e y‖≤m⁻¹ ∧
    ∃ (hs : Summable (fun q : Slot×Slot => ‖preparedKernel m w 1 e L.Z y q.1 q.2‖^2))
      (R : ChargedSpace→L[ℂ]ChargedSpace), R*relativeBlock hs=1 ∧ relativeBlock hs*R=1 ∧
      S e y=R*principalDivision hm hw ∧ (W e y:ℂ)=
        Complex.exp (((1:ℝ):ℂ)*wilsonFirstWeight m w (h y) (preparedPhase e L.Z y))*
          fredholmWeight (preparedKernel m w 1 e L.Z y) hs

def partition (L : Law) (W : Weight) (e : ℝ) := ∫ y,W e y ∂L.μ

def numerator {b : ℕ} (t : Boundary b) (L : Law) (W : Weight) (S : Propagator)
    {J : Type} [Fintype J] [DecidableEq J] (u v : J→ChargedSpace) (e : ℝ) :=
  ∫ a : Joint, (test t a:ℂ)*((W e a.1:ℂ)*openMinor (S e a.1) u v) ∂L.μ.prod L.ν

/-- Factorial-divided bare graph coefficient, including reciprocal vacuum
subtractions. The graph sums use only the free inverse, the displaced
kernel, marked hops, the return and length law, and covariance entries. -/
def coefficient {b : ℕ} (t : Boundary b) (L : Law) (m w : ℝ)
    {J : Type} [Fintype J] [DecidableEq J] (u v : J→ChargedSpace) (k : ℕ) :=
  (k.factorial:ℝ)⁻¹ • normalizedElectricOrder (bareSum t L m w u v) (vacuumSum L m w) k

set_option maxHeartbeats 900000 in
/-- Agreement at all orders. Every fixed mode is allowed, for either
quadrature and for arbitrary finite charged minors, including the empty
minor. The last clause gives the finite-order Taylor error. -/
theorem physical_smooth_graphs {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure Lengths) [IsProbabilityMeasure η] :
    ∃ (L : Law) (W : Weight) (S : Propagator), L.d=d ∧ L.η=η ∧ physical hm hw L W S ∧
      let P := partition L W
      (∀ e,0<P e) ∧ ContDiff ℝ (⊤:ℕ∞) P ∧
      (∀ k, iteratedDeriv k P 0=vacuumSum L m w k) ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] {b : ℕ} (u v : J→ChargedSpace) (t : Boundary b),
        let Q := numerator t L W S u v
        let N := fun e => Q e/(P e:ℂ)
        ContDiff ℝ (⊤:ℕ∞) Q ∧ ContDiff ℝ (⊤:ℕ∞) N ∧
        ∀ n : ℕ, Summable (fun i => ‖(graphs m w u v n).amplitude t L i‖) ∧
          iteratedDeriv n Q 0=bareSum t L m w u v n ∧
          iteratedDeriv n N 0=(n.factorial:ℝ) • coefficient t L m w u v n ∧
          taylorCoeffWithin N n Set.univ 0=coefficient t L m w u v n ∧
          (fun e => N e-∑ k∈range (n+1),e^k • coefficient t L m w u v k) =o[𝓝 0]
            fun e : ℝ => e^n := by
  obtain ⟨ν,Z,W,S,prob,field,hZ,marg,pos,sp,base,obs⟩ :=
    marked_smooth_open_correlations hd hm hw (g:=1) ⟨zero_le_one,le_rfl⟩ η
  let L : Law := { d := d,hd := hd,η := η,ν := ν,hq := prob,Z := Z,hZ := hZ,field := field }
  let P := partition L W
  have coeff {J : Type} [Fintype J] [DecidableEq J] (u v : J→ChargedSpace)
      (f : PreparedSample→ℂ) (hf : MemLp f 2 L.μ) (k : ℕ) :
      Integrable (fun y => f y*preparedProbeOrder hm hw L.hZ u v k y) L.μ ∧
      iteratedDeriv k (fun e => ∫ y,f y*((W e y:ℂ)*openMinor (S e y) u v) ∂L.μ) 0=
        ∫ y,f y*preparedProbeOrder hm hw L.hZ u v k y ∂L.μ := by
    have eq := UV.WilsonCharge.prepared_source_orders hd hm hw η hZ (fun t => marg t) W S
      (fun e y => (base e y).2) u v
    have ae := eq.mono fun y a => congrArg (f y * ·) (a k).1
    obtain ⟨hi,he,_⟩ := (obs u v f hf).2.2 k 0
    exact ⟨hi.congr ae,he.trans (integral_congr_ae ae)⟩
  have den (k : ℕ) : iteratedDeriv k P 0=vacuumSum L m w k := by
    have H := (coeff empty empty (fun _ => 1) (memLp_const 1) k).2
    have norm : (fun e => ∫ y,(1:ℂ)*((W e y:ℂ)*openMinor (S e y) empty empty) ∂L.μ)=
        fun e => (P e:ℂ) := by
      funext e
      simp [openMinor,P,partition,integral_complex_ofReal]
    have sm : ContDiff ℝ (⊤:ℕ∞) P := sp
    rw [norm,UV.WilsonCharge.ofReal_orders sm] at H
    rw [vacuum_average L hm hw]
    simpa only [one_mul,Complex.ofReal_re] using congrArg Complex.re H
  refine ⟨L,W,S,rfl,rfl,base,pos,sp,den,?_⟩
  intro J _ _ b u v t Q N
  let f := fun y : PreparedSample => Complex.ofReal (∫ z,test t (y,z) ∂L.ν)
  have mf : MemLp f 2 L.μ := (marginal_mem_two (test_two t L)).ofReal
  let src := fun e y => (W e y:ℂ)*openMinor (S e y) u v
  have q : Q=fun e => ∫ y,f y*src e y ∂L.μ :=
    funext fun e => (joint_boundary_integral (test_two t L) (src e)
      (fun f' hf' => ((obs u v f' hf').2.2 0 e).1)).2
  have raw (k) : iteratedDeriv k Q 0=bareSum t L m w u v k := by
    rw [q,(bare_average t L hm hw u v k).2.2]
    exact (coeff u v f mf k).2.trans (joint_boundary_integral (test_two t L)
      (preparedProbeOrder hm hw L.hZ u v k) (fun f' hf' => (coeff u v f' hf' k).1)).2.symm
  have sq : ContDiff ℝ (⊤:ℕ∞) Q := by rw [q]; exact (obs u v f mf).2.1
  have sn : ContDiff ℝ (⊤:ℕ∞) N := by unfold N; rw [q]; exact (obs u v f mf).1
  refine ⟨sq,sn,fun n => ⟨(bare_average t L hm hw u v n).2.1,raw n,?_,?_,?_⟩⟩
  · unfold N coefficient
    rw [normalized_electric_response Q P sq sp pos n 0,funext raw,funext den,
      smul_inv_smul₀ (show (n.factorial:ℝ)≠0 by exact_mod_cast Nat.factorial_ne_zero n)]
  · rw [taylorCoeffWithin,iteratedDerivWithin_univ]
    unfold N coefficient
    rw [normalized_electric_response Q P sq sp pos n 0,funext raw,funext den]
  · simpa only [N,coefficient,funext raw,funext den,smul_smul,mul_comm _ ((_:ℝ)⁻¹)] using
      normalized_electric_taylor Q P sq sp pos n

end UV.WilsonCharge.Bare
