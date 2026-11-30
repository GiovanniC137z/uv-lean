import UV.OpenRadiativeMany
import UV.ContinueFiveBallSharp

/-! Exclusive radiation with the original uniform A4 ball rather than a
modified boundary state. The even-dimensional half power is retained all the
way to the measured 124-photon cut. -/

noncomputable section
namespace UV.OpenRadiativeUniform
open Real Set MeasureTheory Filter UV.SectorPlane UV.OpenRadiativeMany
open scoped Topology

/-- On the total rest invariant the squared unit-ball mark has 498 powers
of energy decay, with a uniform bound down to threshold. -/
theorem invariant_mark_bound {m L : ℝ} (hm : 0<m) (hL : 0<L) (u : UnitVector Ball) :
    ∃ C : ℝ, 0<C ∧ ∀ W : ℝ, m≤W →
      (1+W)^498 * ‖normalShellCharacteristic ((L^2*(W^2-m^2)) • u.val)‖^2 ≤ C := by
  obtain ⟨B,hB,h⟩ := normal_shell_pair_sharp (Fin 248) (by simp)
  let K := 2*(1+m^2)+2/L^2
  have K0 : 0<K := by dsimp [K]; positivity
  refine ⟨K^249*B, mul_pos (pow_pos K0 _) hB,?_⟩
  intro W hW
  let z := W^2-m^2
  have z0 : 0≤z := sub_nonneg.mpr (pow_le_pow_left₀ hm.le hW 2)
  let q := L^2*z
  have q0 : 0≤q := mul_nonneg (sq_nonneg _) z0
  have hq : ‖q • u.val‖=q := by rw [norm_smul,u.property,Real.norm_of_nonneg q0,mul_one]
  let G := ‖normalShellCharacteristic (q • u.val)‖
  have b2 : G^2*(1+q)^249 ≤ B := by
    have bt := h (q • u.val)
    rw [hq,Fintype.card_fin] at bt
    exact (le_div_iff₀ (pow_pos (by linarith : 0<1+q) 249)).mp bt
  have Kbase : 2*(1+m^2)≤K := le_add_of_nonneg_right (by positivity)
  have Kquad : 2/L^2≤K := le_add_of_nonneg_left (by positivity)
  have kq : 2*z ≤ K*q := by
    calc
      2*z=(2/L^2)*q := by dsimp [q]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right Kquad q0
  have scale : (1+W)^2 ≤ K*(1+q) := by dsimp only [z] at kq; nlinarith only [sq_nonneg (W-1),Kbase,kq]
  have raised := pow_le_pow_left₀ (sq_nonneg _) scale 249
  rw [mul_pow,←pow_mul,show 2*249=498 by norm_num] at raised
  apply (mul_le_mul_of_nonneg_right raised (sq_nonneg G)).trans
  rw [mul_assoc,mul_comm ((1+q)^249)]
  exact mul_le_mul_of_nonneg_left b2 (pow_nonneg K0.le _)

private def radialEnvelope {n : ℕ} (r : Fin n → ℝ) :=
  ∏ i, (1+|r i|)^(-(126/125):ℝ)

private theorem envelope_integrable (n : ℕ) : Integrable (@radialEnvelope n) volume := by
  have h : Integrable (fun x : ℝ => (1+‖x‖)^(-(126/125):ℝ)) :=
    integrable_one_add_norm (by norm_num)
  exact Integrable.fintype_prod (fun _ : Fin n => h)

/-- The fractional integrable power per independent radius pays for every
logarithmic phase-space factor, uniformly over the angular variables. -/
private theorem budget_bound {m L : ℝ} (hm : 0<m) (hL : 0<L) {n : ℕ} (hn : n≤124)
    (d : UnitVector Ball) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Fin n → UnitVector Spatial) (r : Fin n → ℝ),
      ‖testedBudgetWith normalShellCharacteristic m L d u r‖ ≤ C*radialEnvelope r := by
  obtain ⟨B,hB,H⟩ := invariant_mark_bound hm hL d
  let c := 1+m⁻¹
  have c0 : 0<c := by dsimp [c]; positivity
  refine ⟨B/m^(4*n)*c^n,by positivity,?_⟩
  intro u r
  let W := restEnergy m u r
  let R := 1+W
  let G := ‖normalShellCharacteristic ((L^2*(W^2-m^2)) • d.val)‖
  obtain ⟨mW,ri⟩ := rest_bounds hm u r
  change m≤W at mW
  have W0 := hm.trans_le mW
  have R1 : 1≤R := by dsimp [R]; linarith
  have R0 := zero_lt_one.trans_le R1
  have hM : R^498*G^2 ≤ B := H W mW
  let y := fun i => 1+|r i|
  have y0 i : 0<y i := by dsimp [y]; positivity
  have p0 : 0<∏ i, (y i)^((126/125):ℝ) :=
    Finset.prod_pos fun i _ => rpow_pos_of_pos (y0 i) _
  have hrad (i) : (y i)*(|r i|/(m+|r i|)^2) ≤ c := by
    have mi : 0<m+|r i| := add_pos_of_pos_of_nonneg hm (abs_nonneg _)
    have hy : y i/(m+|r i|) ≤ c := by
      rw [div_le_iff₀ mi]
      dsimp [y,c]
      rw [add_mul,one_mul,mul_add,inv_mul_cancel₀ hm.ne']
      linarith [mul_nonneg (inv_nonneg.mpr hm.le) (abs_nonneg (r i))]
    have hi : |r i|/(m+|r i|) ≤ 1 := (div_le_one mi).mpr (by linarith)
    apply (show (y i)*(|r i|/(m+|r i|)^2) = (y i/(m+|r i|))*(|r i|/(m+|r i|)) by rw [div_mul_div_comm,←sq,mul_div_assoc]).le.trans
    simpa using mul_le_mul hy hi (div_nonneg (abs_nonneg _) mi.le) c0.le
  have hp : (∏ i, (y i)^((1/125):ℝ)) ≤ R := by
    apply (Finset.prod_le_prod (fun i _ => rpow_nonneg (y0 i).le _) (fun i _ =>
      rpow_le_rpow (y0 i).le (add_le_add_left (ri i) 1) (by norm_num : 0≤(1/125:ℝ)))).trans
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←rpow_mul_natCast R0.le]
    apply (rpow_le_rpow_of_exponent_le R1 (show (1/125:ℝ)*(n:ℝ)≤1 by
      have := (show (n:ℝ)≤124 from by exact_mod_cast hn)
      linarith)).trans_eq
    rw [rpow_one]
  have hfac (i) : |r i|/(m+|r i|)^2 * (y i)^((126/125):ℝ) ≤ c*(y i)^((1/125):ℝ) := by
    rw [show (126/125:ℝ)=1+1/125 by norm_num,rpow_add (y0 _),rpow_one]
    calc
      _ = ((y i)*(|r i|/(m+|r i|)^2))*(y i)^((1/125):ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrad i) (rpow_nonneg (y0 _).le _)
  have hp2 : (∏ i, |r i|/(m+|r i|)^2) * (∏ i, (y i)^((126/125):ℝ)) ≤ c^n*R := by
    rw [←Finset.prod_mul_distrib]
    apply (Finset.prod_le_prod (fun i _ => mul_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))
      (rpow_nonneg (y0 i).le _)) (fun i _ => hfac i)).trans
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hp (pow_nonneg c0.le _)
  have hW : W^(4*n)*R*G^2 ≤ B := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ W0.le
      (show W≤R by dsimp [R]; linarith) _) R0.le) (sq_nonneg _)).trans
    rw [←pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ R1 (show 4*n+1≤498 by omega)) (sq_nonneg _)).trans hM
  change ‖(W/m)^(4*n)*G^2*(∏ i, |r i|/(m+|r i|)^2)‖ ≤ _ * _
  have he : radialEnvelope r = (∏ i, (y i)^((126/125):ℝ))⁻¹ := by
    simp only [radialEnvelope,y,rpow_neg (y0 _).le,Finset.prod_inv_distrib]
  rw [he,← div_eq_mul_inv,le_div_iff₀ p0,Real.norm_of_nonneg (by positivity),mul_assoc _ (∏ i, |r i|/(m+|r i|)^2)]
  apply (mul_le_mul_of_nonneg_left hp2 (by positivity : 0≤(W/m)^(4*n)*G^2)).trans
  calc
    _ = (W^(4*n)*R*G^2)/m^(4*n)*c^n := by rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hW (pow_nonneg hm.le _))
      (pow_nonneg c0.le _)

/-- At every multiplicity n≤124, the original uniform ball suppresses the
complete tested Dirac permutation sum in the positive-photon cut. -/
theorem original_cut_integrable (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (hn : n≤124)
    (plane : Plane E) (ε : Evolution) (h : Option Height) (c : Bool) {m L : ℝ}
    (hm : 0<m) (hL : 0<L) (d : UnitVector Ball)
    (μ : Measure (Directions n)) [IsFiniteMeasure μ] :
    Integrable (cutWith normalShellCharacteristic Q plane ε h c m L d) (μ.prod volume) := by
  obtain ⟨C,_,hB⟩ := budget_bound hm hL hn d
  let K := ((n.factorial:ℝ)*3^n)^2
  apply (((envelope_integrable n).const_mul (K*C)).comp_snd μ).mono'
    (measurable_cut _ normal_shell_characteristic_continuous.measurable Q plane ε h c hm L d).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    simpa only [mul_assoc,K,Function.comp_apply] using
      (cut_le_budget normalShellCharacteristic Q plane ε h c hm L d z).trans
        (mul_le_mul_of_nonneg_left (hB z.1.1 z.2) (sq_nonneg _))

/-- The original uniform mark permits removal of the common positive height
in both characters, including on the positive radial orthant. -/
theorem original_cut_boundary (Q : SpinTest) {E : Type*} [NormedAddCommGroup E] {n : ℕ} (hn : n≤124)
    (plane : Plane E) (ε : Evolution) (h : ℕ → Height)
    (hl : Tendsto (fun j => (h j : ℝ)) atTop (𝓝 0)) (c : Bool)
    {m L : ℝ} (hm : 0<m) (hL : 0<L) (d : UnitVector Ball)
    (μ : Measure (Directions n)) [IsFiniteMeasure μ] (s : Set (Directions n × (Fin n → ℝ))) :
    Tendsto (fun j => ∫ z in s, cutWith normalShellCharacteristic Q plane ε (some (h j)) c m L d z ∂μ.prod volume)
      atTop (𝓝 (∫ z in s, cutWith normalShellCharacteristic Q plane ε none c m L d z ∂μ.prod volume)) := by
  obtain ⟨C,_,hB⟩ := budget_bound hm hL hn d
  let K := ((n.factorial:ℝ)*3^n)^2
  apply tendsto_integral_of_dominated_convergence (fun z => (K*C)*radialEnvelope z.2)
    (fun j => (measurable_cut _ normal_shell_characteristic_continuous.measurable Q plane ε (some (h j)) c hm L d).aestronglyMeasurable)
    (((envelope_integrable n).const_mul (K*C)).comp_snd μ).integrableOn
  · exact fun j => ae_of_all _ fun z => by
      simpa only [mul_assoc,K] using (cut_le_budget normalShellCharacteristic Q plane ε (some (h j)) c hm L d z).trans
        (mul_le_mul_of_nonneg_left (hB z.1.1 z.2) (sq_nonneg _))
  · exact ae_of_all _ (cut_limit normalShellCharacteristic Q plane ε h hl c hm L d)

end UV.OpenRadiativeUniform
