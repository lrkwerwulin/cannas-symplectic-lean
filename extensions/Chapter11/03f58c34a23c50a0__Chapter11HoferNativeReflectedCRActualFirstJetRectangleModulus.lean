import CannasHarness.Chapter11HoferNativeCRJetCommonWindowModulus

/-! The original reflected first jet has a genuine coordinate
square-root modulus on one inner rectangle. The same Hessian and
mixed G from the preceding true weak tests give the energy controls. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22700000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_reflected_first_jet_sqrt_rectangle_energy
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
    ∃ ε>0,closedBall p ε⊆U ∧ ∃ γ>0,γ<ε ∧
      let μ := (ν).restrict (ball p ε)
      ∃ (H G : Fin 2→Fin 2→P→W) (B : Fin 2→ℝ),
        (∀ i,0≤B i) ∧ (∀ i j,MemLp (H i j) 2 μ) ∧ (∀ i,MemLp (G i 0) 2 μ) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        (∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity μ (H i 0) (G i 0) φ domainT ∧
          NativeHoferCRWeakVectorTestIdentity μ (H i 1) (G i 0) φ domainS) ∧
        (∀ i,nativeHoferCRJetEnergy p γ (G i 0)≤4*B i) ∧
        ∀ i,NativeHoferCRJetCoordinateModulus p γ (Q i)
          (nativeHoferCRJetEnergyBudget γ (nativeHoferCRJetEnergy p γ (H i 0)) (nativeHoferCRJetEnergy p γ (G i 0)))
          (nativeHoferCRJetEnergyBudget γ (nativeHoferCRJetEnergy p γ (H i 1)) (nativeHoferCRJetEnergy p γ (G i 0))) := by
  let Q := nativeHoferCRWeakFirst (nativeHoferEvenOddExtension v)
  obtain ⟨δ,hδ,hDU,ε,hε,hεδ,H,G,B,hB,hH,hWT,_hD,hG,hNM⟩ :=
    actual_native_hofer_reflected_has_mixed_normal_third_weak_derivatives C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  let γ := ε/2
  have he : ε<δ := hεδ.trans (by linarith)
  have hCE : closedBall p ε⊆ball p δ := closedBall_subset_ball he
  have hCU := hCE.trans hDU
  have hS := ball_subset_ball (x:=p) he.le
  have hγ : 0<γ := half_pos hε
  have hγε : γ<ε := half_lt_self hε
  let μ := (ν).restrict (ball p ε)
  have hQ (i : Fin 2) : ContinuousOn (Q i) (closedBall p ε) :=
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).mono hCU).clm_apply continuousOn_const
  have hHL (i j : Fin 2) : MemLp (H i j) 2 μ :=
    (hH i j).mono_measure (Measure.restrict_mono_set ν hS)
  have hGL (i : Fin 2) : MemLp (G i 0) 2 μ := (hG i 0).1
  have hT (i j : Fin 2) (φ : P→ℝ) (hc : ContDiff ℝ 1 φ) (hs : tsupport φ⊆ball p ε) :
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j) :=
    native_hofer_CR_weak_test_nested_restriction ν hS (Q i) (H i j) φ _ hs (hWT i j φ hc (hs.trans hS))
  have hM (i : Fin 2) (φ : P→ℝ) (hc : ContDiff ℝ 1 φ) (hs : tsupport φ⊆ball p ε) :
      NativeHoferCRWeakVectorTestIdentity μ (H i 0) (G i 0) φ domainT :=
    (hG i 0).2.2 φ hc hs
  refine ⟨ε,hε,hCU,γ,hγ,hγε,H,G,B,hB,hHL,hGL,hT,
    (fun i φ hc hs=>⟨hM i φ hc hs,hNM i φ hc hs⟩),?_,?_⟩
  · intro i
    have h₂ := (hG i 0).2.1
    refine le_trans ?_ h₂
    unfold nativeHoferCRJetEnergy
    exact setIntegral_mono_set (MemLp.integrable_norm_pow (p:=2) (hGL i) (by decide))
      (ae_of_all _ (fun _=>sq_nonneg _)) (ae_of_all _ (ball_subset_ball hγε.le))
  · intro i
    exact native_hofer_CR_true_weak_jet_rectangle_energy_modulus p ε γ hγ hγε
      (Q i) (H i) (G i 0) (hQ i) (hHL i) (hGL i) (hT i) (hM i)

#print axioms actual_native_hofer_reflected_first_jet_sqrt_rectangle_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
