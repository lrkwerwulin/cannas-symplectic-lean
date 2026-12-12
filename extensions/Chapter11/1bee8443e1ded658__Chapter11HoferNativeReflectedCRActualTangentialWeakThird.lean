import CannasHarness.Chapter11HoferNativeCRDirectionalWeakRieszFromDifferences

/-! Assemble four real Riesz representatives in the native target.
Every actual weak Hessian entry has a true seam-tangential weak
derivative on one common smaller ball. No normal derivative is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22500000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal InnerProductSpace
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_vector_directional_weak_Riesz_from_differences
    (p : P) (ε γ : ℝ) (hγε : γ≤ε) (u : P→W) (hu : MemLp u 2 (Measure.restrict ν (ball p ε)))
    (e : P) (h : ℕ→ℝ) (hlim : Tendsto h atTop (𝓝 0)) (hNe : ∀ n,h n≠0)
    (hshift : ∀ n,(fun z : P=>z+h n • e) '' ball p γ⊆ball p ε)
    (B : ℝ) (hB₀ : 0≤B)
    (hD : ∀ n,MemLp (nativeHoferCRVectorDifference u e (h n)) 2 (Measure.restrict ν (ball p γ)))
    (hB : ∀ n,(∫ z in ball p γ,‖nativeHoferCRVectorDifference u e (h n) z‖^2 ∂ν)≤B) :
    let μ := Measure.restrict ν (ball p γ)
    ∃ G : P→W,MemLp G 2 μ ∧ (∫ z,‖G z‖^2 ∂μ)≤4*B ∧
      ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
        NativeHoferCRWeakVectorTestIdentity μ u G φ e := by
  let μ := Measure.restrict ν (ball p γ)
  let ℓ := nativeHoferCRWeakTargetCoordinate
  have hRep (k : Fin 4) : ∃ g : NativeHoferCRRealLpTwo μ,‖g‖≤Real.sqrt B ∧
      ∀ φ : nativeHoferCRLocalScalarTests (ball p γ),
        Integrable (fun z=>g z*(φ : P→ℝ) z) μ ∧
        (∫ z,g z*(φ : P→ℝ) z ∂μ)= -(∫ z,ℓ k (u z)*fderiv ℝ (φ : P→ℝ) z e ∂μ) :=
    native_hofer_CR_scalar_directional_Riesz_of_uniform_weak_differences p ε γ hγε u hu e h hlim hNe hshift
      B hD hB (ℓ k) (native_hofer_CR_weak_target_projection_le_one k)
  choose g hg hVal using hRep
  let V : Fin 4→P→ℝ := fun k=>g k
  let G := nativeHoferCRWeakAssembledVector V
  have hG : MemLp G 2 μ := native_hofer_CR_weak_assembled_memLp μ V (fun k=>Lp.memLp (g k))
  have hK (k : Fin 4) : (∫ z,(g k) z^2 ∂μ)≤B := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hg k) 2
    rw [native_hofer_real_Lp_two_stock_norm_sq,Real.sq_sqrt hB₀] at h
    simpa only [nativeHoferRealLpTwoIntegralInner,pow_two] using h
  have hI (k : Fin 4) : Integrable (fun z=>(g k) z^2) μ := native_hofer_real_Lp_two_square_integrable μ (g k)
  have i01 : Integrable (fun z=>(g 0) z^2+(g 1) z^2) μ := (hI 0).add (hI 1)
  have i012 : Integrable (fun z=>(g 0) z^2+(g 1) z^2+(g 2) z^2) μ := i01.add (hI 2)
  have hE : (∫ z,‖G z‖^2 ∂μ)≤4*B := by
    calc
      _≤∫ z,(g 0) z^2+(g 1) z^2+(g 2) z^2+(g 3) z^2 ∂μ :=
        integral_mono (MemLp.integrable_norm_pow (p:=2) hG (by decide)) (i012.add (hI 3))
          (fun z=>(native_hofer_CR_four_coordinate_square_bounds (G z)).1)
      _≤_ := by
        rw [integral_add i012 (hI 3),integral_add i01 (hI 2),integral_add (hI 0) (hI 1)]
        linarith [hK 0,hK 1,hK 2,hK 3]
  refine ⟨G,hG,hE,?_⟩
  intro φ hφ hφS
  let ψ : nativeHoferCRLocalScalarTests (ball p γ) := ⟨φ,hφ,hφS⟩
  have hL : Integrable (fun z=>φ z • G z) μ :=
    native_hofer_CR_weak_assembled_smul_integrable μ V φ (fun k=>(hVal k ψ).1)
  have hR : Integrable (fun z=>fderiv ℝ φ z e • u z) μ :=
    native_hofer_CR_ball_directional_test_field_integrable p γ φ hφ hφS u
      (hu.mono_measure (Measure.restrict_mono_set ν (ball_subset_ball hγε))) e
  refine ⟨hL,hR,?_⟩
  apply native_hofer_CR_weak_target_projection_ext
  intro k
  change ℓ k (∫ z,φ z • G z ∂μ)=ℓ k (-(∫ z,fderiv ℝ φ z e • u z ∂μ))
  rw [←(ℓ k).integral_comp_comm hL,map_neg,←(ℓ k).integral_comp_comm hR]
  have heL : (fun z=>ℓ k (φ z • G z))=fun z=>(g k) z*φ z := by
    funext z
    rw [map_smul,smul_eq_mul]
    change φ z*nativeHoferCRWeakTargetCoordinate k (nativeHoferCRWeakAssembledVector V z)=V k z*φ z
    rw [native_hofer_CR_weak_projection_assembled,mul_comm]
  have heR : (fun z=>ℓ k (fderiv ℝ φ z e • u z))=fun z=>ℓ k (u z)*fderiv ℝ φ z e := by
    funext z
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [heL,heR]
  exact (hVal k ψ).2

theorem actual_native_hofer_reflected_has_tangential_third_weak_derivatives
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let Q := nativeHoferCRWeakFirst f
    ∃ ε>0,ball p ε⊆U ∧ ∃ γ>0,γ<ε/8 ∧
      ∃ (H G : Fin 2→Fin 2→P→W) (B : Fin 2→ℝ),
        (∀ i,0≤B i) ∧
        (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        (∀ h : ℝ,h≠0→|h|<ε/4→∀ i,
          (∀ j,MemLp (nativeHoferCRVectorDifference (H i j) domainT h) 2 (Measure.restrict ν (ball p γ))) ∧
          (∫ z in ball p γ,‖nativeHoferCRVectorDifference (H i 0) domainT h z‖^2 ∂ν)+
            (∫ z in ball p γ,‖nativeHoferCRVectorDifference (H i 1) domainT h z‖^2 ∂ν)≤B i) ∧
        (∀ i j,MemLp (G i j) 2 (Measure.restrict ν (ball p γ)) ∧
          (∫ z in ball p γ,‖G i j z‖^2 ∂ν)≤4*B i ∧
          ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
            NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p γ)) (H i j) (G i j) φ domainT) := by
  dsimp only
  obtain ⟨ε,hε,hBU,γ,hγ,hγε,H,B,hB,hH,hTest,hDifference⟩ :=
    actual_native_hofer_reflected_weak_tangential_derivative_energy C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let h := nativeHoferCRPositiveStep (ε/4)
  have h0 (n : ℕ) : 0<h n ∧ h n<ε/4 := native_hofer_CR_positive_step_lt (by linarith) n
  have hh (n : ℕ) : h n≠0 := (h0 n).1.ne'
  have ha (n : ℕ) : |h n|<ε/4 := by rw [abs_of_pos (h0 n).1]; exact (h0 n).2
  have hshift (n : ℕ) : (fun z : P=>z+h n • domainT) '' ball p γ⊆ball p ε := by
    apply (native_hofer_CR_fixed_inner_ball_shift_subset p (h n • domainT) ε γ ?_).2
    rw [norm_smul,native_hofer_CR_domain_basis_norm_one.2,mul_one,Real.norm_eq_abs]
    linarith [ha n]
  have hData (i j : Fin 2) (n : ℕ) :
      MemLp (nativeHoferCRVectorDifference (H i j) domainT (h n)) 2 (Measure.restrict ν (ball p γ)) ∧
      (∫ z in ball p γ,‖nativeHoferCRVectorDifference (H i j) domainT (h n) z‖^2 ∂ν)≤B i := by
    obtain ⟨hm,hs⟩ := hDifference (h n) (hh n) (ha n) i
    refine ⟨hm j,?_⟩
    have hNonneg (k : Fin 2) : 0≤∫ z in ball p γ,‖nativeHoferCRVectorDifference (H i k) domainT (h n) z‖^2 ∂ν :=
      integral_nonneg (fun _=>sq_nonneg _)
    fin_cases j
    · exact (le_add_of_nonneg_right (hNonneg 1)).trans hs
    · exact (le_add_of_nonneg_left (hNonneg 0)).trans hs
  have hRep (i j : Fin 2) : ∃ G : P→W,MemLp G 2 (Measure.restrict ν (ball p γ)) ∧
      (∫ z in ball p γ,‖G z‖^2 ∂ν)≤4*B i ∧
      ∀ (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
        NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p γ)) (H i j) G φ domainT :=
    native_hofer_CR_vector_directional_weak_Riesz_from_differences p ε γ (by linarith) (H i j) (hH i j)
      domainT h (native_hofer_CR_positive_step_tendsto_zero (ε/4)) hh hshift (B i) (hB i)
      (fun n=>(hData i j n).1) (fun n=>(hData i j n).2)
  choose G hG using hRep
  exact ⟨ε,hε,hBU,γ,hγ,hγε,H,G,B,hB,hH,hTest,hDifference,hG⟩

#print axioms native_hofer_CR_vector_directional_weak_Riesz_from_differences
#print axioms actual_native_hofer_reflected_has_tangential_third_weak_derivatives
end CannasHarness.Smooth.Ch11HoferNativeBoundary
