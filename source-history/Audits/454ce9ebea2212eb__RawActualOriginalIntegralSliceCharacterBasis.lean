import CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
open CannasHarness.Chapter28ActualWeightDualBasis

def negativeRow : Matrix Unit Unit ℤ := fun _ _↦ -1

theorem actualNegativePhase_faithful : Injective (actualWeightPhaseHom negativeRow) := by
  intro a b h
  have hInv : (a ())⁻¹=(b ())⁻¹ := by
    simpa [actualWeightPhaseHom,negativeRow] using congrFun h ()
  funext i
  cases i
  exact inv_injective hInv

/-- A nontrivial winding of -1 must keep the negative primitive.
This guards against an unsigned period or orientation argument. -/
theorem raw_negative_weight_dual_primitive :
    let L := actualWeightLatticeEquiv negativeRow rfl actualNegativePhase_faithful
    (actualWeightPrimitiveBasis L () ())= -1 ∧
      actualWeightPhaseHom negativeRow (actualTorusPeriodization
        ((1/2:ℝ) • realIntegerLatticePoint (actualWeightPrimitiveBasis L ()))) ()=Circle.exp Real.pi := by
  let L := actualWeightLatticeEquiv negativeRow rfl actualNegativePhase_faithful
  let c := actualWeightPrimitiveBasis L ()
  have cL : L c=Pi.basisFun ℤ Unit () := L.apply_symm_apply _
  have h : (∑ j:Unit,(-1:ℤ)*c j)=1 := by
    have hc := congrFun cL ()
    rw [actualWeightLatticeEquiv_apply] at hc
    change Matrix.mulVec negativeRow c ()=Pi.basisFun ℤ Unit () () at hc
    simpa [Matrix.mulVec,dotProduct,negativeRow,Pi.basisFun_apply] using hc
  have hm : -c ()=1 := by simpa using h
  refine ⟨?_,?_⟩
  · change c ()= -1
    omega
  · have hc := congrFun (actualWeightPrimitive_period negativeRow rfl actualNegativePhase_faithful () (1/2:ℝ)) ()
    change actualWeightPhaseHom negativeRow (actualTorusPeriodization
        ((1/2:ℝ) • realIntegerLatticePoint c)) ()=
      Circle.exp (2*Real.pi*((1/2:ℝ) • Pi.basisFun ℝ Unit ()) ()) at hc
    rw [Pi.smul_apply,Pi.basisFun_apply,Pi.single_eq_same,smul_eq_mul,mul_one,
      show (2:ℝ)*Real.pi*(1/2)=Real.pi by ring] at hc
    exact hc

variable {I J N E M : Type} [Fintype I] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- Original hypotheses only: the unchanged full stabilizer has
topological weight coordinates that diagonalize the same native
slice, and their original primitive cocharacters have period one. -/
theorem raw_original_toric_full_phase_and_primitives
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N) :
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(b:Basis K ℂ W)(Φ:↥(ψ.stabilizer p)≃ₜ*(K→Circle))(B:Basis K ℤ (I→ℤ)),
        (∀ h:ψ.stabilizer p,∀ k:K,Q h (b k)=(Φ h k:ℂ) • b k) ∧
        ∀ (k:K) (t:ℝ),χ.symm (actualTorusPeriodization (t • realIntegerLatticePoint (B k)))=1 ↔
          ∃ z:ℤ,(z:ℝ)=t := by
  obtain ⟨W,Q,P,K,hK,b,φ,A,L,_hUW,_hD,_hB,_hW,_hQ,hPhase,_hAmbient⟩ :=
    exists_actualOriginalNativeSliceIntegralCharacterBasis ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  exact ⟨W,Q,P,K,b,L.fullPhase,L.primitive,fun h k↦hPhase k h,L.primitive_exact_period⟩

#print axioms raw_negative_weight_dual_primitive
#print axioms raw_original_toric_full_phase_and_primitives
end CannasHarness.RawActualOriginalIntegralSliceCharacterBasis
