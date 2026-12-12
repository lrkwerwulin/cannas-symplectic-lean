import CannasHarness.Chapter11HoferNativeReflectedCRActualFirstJetRectangleModulus

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRFirstJetRectangleModulusRaw

local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem original_first_jets_true_sqrt_energy_on_one_rectangular_window
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) (r : ℝ)
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z (0,1)=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z (1,0)))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let e : Fin 2→P := ![(1,0),(0,1)]
    let Q := fun (i : Fin 2) z=>fderiv ℝ f z (e i)
    ∃ ε>0,closedBall p ε⊆U ∧ ∃ γ>0,γ<ε ∧
      let a := p.1-γ
      let b := p.1+γ
      let c := p.2-γ
      let d := p.2+γ
      let S := Ioo a b×ˢIoo c d
      let E := fun (u : P→W)=>∫ z in S,‖u z‖^2 ∂ν
      ∃ (H G : Fin 2→Fin 2→P→W) (B : Fin 2→ℝ),
        (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
        (∀ i,MemLp (G i 0) 2 (Measure.restrict ν (ball p ε)) ∧ E (G i 0)≤4*B i) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          (∫ z in ball p ε,φ z • H i j z ∂ν)=
            -(∫ z in ball p ε,fderiv ℝ φ z (e j) • Q i z ∂ν)) ∧
        (∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          (∫ z in ball p ε,φ z • G i 0 z ∂ν)=
            -(∫ z in ball p ε,fderiv ℝ φ z (0,1) • H i 0 z ∂ν) ∧
          (∫ z in ball p ε,φ z • G i 0 z ∂ν)=
            -(∫ z in ball p ε,fderiv ℝ φ z (1,0) • H i 1 z ∂ν)) ∧
        (∀ (i : Fin 2) (s s' t : ℝ),s∈Icc a b→s'∈Icc a b→t∈Icc c d→
          ‖Q i (s,t)-Q i (s',t)‖^2≤ |s-s'| *(E (H i 0)/γ+4*γ*E (G i 0))) ∧
        ∀ (i : Fin 2) (s t t' : ℝ),s∈Icc a b→t∈Icc c d→t'∈Icc c d→
          ‖Q i (s,t)-Q i (s,t')‖^2≤ |t-t'| *(E (H i 1)/γ+4*γ*E (G i 0)) := by
  dsimp only
  obtain ⟨ε,hε,hUε,γ,hγ,hγε,H,G,B,_hB,hH,hG,hT,hM,hBnd,hQ⟩ :=
    actual_native_hofer_reflected_first_jet_sqrt_rectangle_energy C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  have hRect : Ioo (p.1-γ) (p.1+γ)×ˢIoo (p.2-γ) (p.2+γ)=ball p γ := by
    rcases p with ⟨s,t⟩
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hK (E M : ℝ) : nativeHoferCRJetEnergyBudget γ E M=E/γ+4*γ*M := by
    unfold nativeHoferCRJetEnergyBudget
    field_simp [ne_of_gt hγ]
    ring
  refine ⟨ε,hε,hUε,γ,hγ,hγε,H,G,B,hH,?_,
    (fun i j φ hc hs=>(hT i j φ hc hs).2.2),
    (fun i φ hc hs=>⟨((hM i φ hc hs).1).2.2,((hM i φ hc hs).2).2.2⟩),?_,?_⟩
  · intro i
    exact ⟨hG i,by simpa only [hRect,nativeHoferCRJetEnergy] using hBnd i⟩
  · intro i s s' t hs hs' ht
    simpa only [hRect,hK,nativeHoferCRJetEnergy,nativeHoferCRWeakFirst,nativeHoferCRWeakAxis,
      CannasHarness.Smooth.Ch11HoferEnergy.domainS,CannasHarness.Smooth.Ch11HoferEnergy.domainT] using (hQ i).normal s s' t hs hs' ht
  · intro i s t t' hs ht ht'
    simpa only [hRect,hK,nativeHoferCRJetEnergy,nativeHoferCRWeakFirst,nativeHoferCRWeakAxis,
      CannasHarness.Smooth.Ch11HoferEnergy.domainS,CannasHarness.Smooth.Ch11HoferEnergy.domainT] using (hQ i).tangent s t t' hs ht ht'

#print axioms original_first_jets_true_sqrt_energy_on_one_rectangular_window
end ActualHoferReflectedCRFirstJetRectangleModulusRaw
