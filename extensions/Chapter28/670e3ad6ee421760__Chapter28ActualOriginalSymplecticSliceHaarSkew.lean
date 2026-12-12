import CannasHarness.Chapter28ActualClosedStabilizerFaithfulSlice
import CannasHarness.Chapter28ActualStockHaarSliceMetric
import CannasHarness.Chapter28ActualSymplecticMetricSkew

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalSymplecticSliceHaarSkew
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualClosedStabilizerFaithfulSlice
open CannasHarness.Chapter28ActualStockHaarSliceMetric
open CannasHarness.Chapter28ActualSymplecticMetricSkew

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- From the literal original native faithful slice, construct an actual
positive normalized Haar pairing, its exact first-slot skew operator,
and the actual positive symmetric operator for spectral normalization.
The original norm is not changed, and no polar root is an input or
claimed by this result. -/
theorem exists_actualOriginalNativeSliceHaarSkew
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    let U : Submodule ℝ E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(g:LinearMap.BilinForm ℝ W)(A:W→ₗ[ℝ]W),
      let L := actualSkewPositiveSquare A
      U⊔W=Uᵒ[B] ∧ Disjoint U W ∧ Injective Q ∧
      (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
      (∀x y:W,g x y=g y x) ∧ (∀x:W,x≠0→0<g x x) ∧
      (∀(h:ψ.stabilizer p)(x y:W),g (Q h x) (Q h y)=g x y) ∧
      (∀x y:W,g (A x) y=(B.restrict W) x y) ∧ Injective A ∧
      (∀x y:W,g (A x) y= -g x (A y)) ∧
      (∀(h:ψ.stabilizer p)(x:W),A (Q h x)=Q h (A x)) ∧
      (∀x y:W,g (L x) y=g x (L y)) ∧ (∀x:W,x≠0→0<g (L x) x) ∧
      ∀(h:ψ.stabilizer p)(x:W),L (Q h x)=Q h (L x) := by
  let B := actualNativeOrbitBilinear Ω.form p
  obtain ⟨W,Q,hUW,hDisj,hND,hQ,hForm,hSmooth,_hCont,hI⟩ :=
    exists_actualOriginalNativeFaithfulSymplecticSliceRep ψ p C χ hMark Ω μ hψ hμ hEff
  let R : T→*(W≃L[ℝ]W) := Q.comp χ.symm.toMonoidHom
  have hR : Continuous (fun t:T↦(R t).toContinuousLinearMap) := hSmooth.continuous
  let D := actualSliceBasisDot (Module.finBasis ℝ W)
  let g := actualStockHaarSliceMetric R hR D
  obtain ⟨hSym,hPos,hInv⟩ := actualStockHaarSliceMetric_properties R hR D
    (actualSliceBasisDot_symmetric _) (actualSliceBasisDot_positive _)
  have hG (h:ψ.stabilizer p) (x y:W) : g (Q h x) (Q h y)=g x y := by
    have he := hInv (χ h) x y
    change g (Q (χ.symm (χ h)) x) (Q (χ.symm (χ h)) y)=g x y at he
    simpa only [χ.symm_apply_apply] using he
  have hg : g.Nondegenerate := actualPositiveMetric_nondegenerate g hPos
  have hAlt : (B.restrict W).IsAlt := fun w↦actualNativeOrbitBilinear_alt Ω.form p w.val
  let A := actualMetricSkewOperator g (B.restrict W) hg
  have hAi := actualMetricSkewOperator_injective g (B.restrict W) hg hND
  have hA := actualMetricSkewOperator_skew g (B.restrict W) hg hSym hAlt
  have hAQ (h:ψ.stabilizer p) (x:W) : A (Q h x)=Q h (A x) :=
    actualMetricSkewOperator_commutes g (B.restrict W) hg (Q h).toLinearEquiv
      (hG h) (hForm h) x
  obtain ⟨hLSym,hLPos⟩ := actualSkewPositiveSquare_properties g A hSym hPos hAi hA
  exact ⟨W,Q,g,A,hUW,hDisj,hI,hQ,hSym,hPos,hG,actualMetricSkewOperator_eval g (B.restrict W) hg,
    hAi,hA,hAQ,hLSym,hLPos,fun h↦actualSkewPositiveSquare_commutes A (Q h).toLinearMap (hAQ h)⟩

#print axioms exists_actualOriginalNativeSliceHaarSkew
end CannasHarness.Chapter28ActualOriginalSymplecticSliceHaarSkew
