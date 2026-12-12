import CannasHarness.Chapter28ActualOriginalRawAngularIsotropy

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalRawFreePairing
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualOriginalRawCenterOrientations
open CannasHarness.Chapter28ActualRawSliceAxisWeights
open CannasHarness.Chapter28ActualRawCenterCoframeLinear
open CannasHarness.Chapter28ActualOriginalRawAngularIsotropy

variable {N I J Y E M:Type} [Fintype N] [Fintype I] [Fintype J] [DecidableEq I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "W" => (I→ℂ)
local notation "F" => (Y×W)
local notation "V" => (D×F)
local notation "Z" => ((D×Y)×W)
local notation "X" => (L×F)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace V X := prodChartedSpace D L F F

omit [DecidableEq I] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The ordinary original smooth mixed chart determines the exact
free tangent dimension from the actual dimension of the original
toric manifold and the literal full native period basis. -/
theorem actualOriginalRawFreeModel_finrank
    (R:Basis (I⊕J) ℝ (N→ℝ)) (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (x:X) (hx:x∈e.source)
    (hDim:finrank ℝ E=2*Fintype.card N) :
    FiniteDimensional ℝ Y ∧ finrank ℝ Y=Fintype.card J := by
  let dd : V≃L[ℝ]E := (PartialDiffeomorph.isLocalDiffeomorphAt Iₓ Iₘ ∞ e hx).mfderivToContinuousLinearEquiv
    (by simp : (∞:ℕ∞ω)≠0)
  let y₀ : Y→ₗ[ℝ]V := (LinearMap.inr ℝ D F).comp (LinearMap.inl ℝ Y W)
  have hy : Injective y₀ := fun _ _ h↦congrArg (fun v:V↦v.2.1) h
  letI : FiniteDimensional ℝ Y :=
    FiniteDimensional.of_injective (dd.toLinearEquiv.toLinearMap.comp y₀) (dd.injective.comp hy)
  have hD : finrank ℝ D=Fintype.card J := by
    change finrank ℝ (J→EuclideanSpace ℝ (Fin 1))=_
    rw [Module.finrank_pi_fintype]
    simp
  have hW : finrank ℝ W=Fintype.card I*2 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
  have hBasis : Fintype.card (I⊕J)=Fintype.card N :=
    (Module.finrank_eq_card_basis R).symm.trans (Module.finrank_pi ℝ)
  rw [Fintype.card_sum] at hBasis
  have h := dd.toLinearEquiv.finrank_eq
  change finrank ℝ V=finrank ℝ E at h
  rw [Module.finrank_prod,Module.finrank_prod,hD,hW,hDim] at h
  exact ⟨inferInstance,by omega⟩

/-- The actual original signed free pairing is constructed from the
original Hamiltonian law and genuine native orbit chart. Its
surjectivity uses the true center symplectic form, not an input
coframe or global affine-normalization hypothesis. -/
theorem exists_actualOriginalRawSignedFreePairing
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hη:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀k:I⊕J,realIntegerLatticePoint (B k)=R k) (hDim:finrank ℝ E=2*Fintype.card N)
    (α:(I→Circle)→*G) (e:PartialDiffeomorph Iₓ Iₘ X M ∞)
    (hCenter:((1:L),(0:F))∈e.source)
    (hOrbit:∀l:L,e (l,0)=ψ.action (actualBookStockFreeMonomial B l) (e (1,0)))
    (hAct:∀c:I→Circle,∀x∈e.source,
      e (x.1,actualStockTransverseRotation Y c x.2)=ψ.action (α c) (e x)) :
    ∃ P:Y≃L[ℝ](J→ℝ),∀y:Y,∀j:J,
      let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (1,0)
      Form.eval₂ η.form (e (1,0))
        (ψ.fundamental (actualStockPeriodExponentialJet (R (Sum.inr j))) (e (1,0)))
        (d (0,(y,0)))=P y j := by
  let β := actualOriginalRawCenterBilinear e η.form (1,0)
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) (1,0)
  let p := e ((1:L),(0:F))
  let b := actualRawFreeAngleBasis (J:=J)
  have hD := actualOriginalRawFreeModel_finrank R e (1,0) hCenter hDim
  letI : FiniteDimensional ℝ Y := hD.1
  have hAlt := actualOriginalRawCenterBilinear_alt e η.form (1,0)
  have hND := actualOriginalRawCenterBilinear_nondegenerate e η (1,0) hCenter
  have hi := actualOriginalRawAngularIsotropy ψ η μ hμ B R hR e hCenter hOrbit
  have hWeights := actualOriginalRawCenter_sliceWeights_and_orientation ψ η hη α e (1:L) (0:Y) hCenter hAct
  have hAxes (i:I)(z:ℂ)(u:D) : β (actualRawCenterAxis i z) (actualRawAngleIn u)=0 :=
    hWeights.1 i (actualRawAngleIn u) rfl z
  obtain ⟨P,hP⟩ := exists_actualRawCenterFreeCoframe b β hAlt hND hi hAxes hD.2
  refine ⟨P,fun y j↦?_⟩
  have hh := hP y j
  rw [actualOriginalRawCenterBilinear_eval] at hh
  change P y j=Form.eval₂ η.form p (d (b j,0)) (d (0,(y,0))) at hh
  rw [actualOriginalRawAngularJet_column ψ B R hR e hCenter hOrbit j] at hh
  exact hh.symm

#print axioms actualOriginalRawFreeModel_finrank
#print axioms exists_actualOriginalRawSignedFreePairing
end CannasHarness.Chapter28ActualOriginalRawFreePairing
