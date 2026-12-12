import CannasHarness.Chapter28ActualOriginalSymplecticSliceCompatibleComplex
import CannasHarness.Chapter28NativeHermitianCoreFromCompatible

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualOriginalNativeHermitianSlice
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalSymplecticSliceCompatibleComplex
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

section Lift
variable {H V:Type} [Group H] [AddCommGroup V] [Module ℝ V]

/-- The literal same real action becomes an actual complex linear
representation for the scalar structure determined by J. The
original norm is not confused with the Hermitian norm. -/
def actualHermitianComplexRepresentation
    (P:NativeCompatibleHermitianData V) (Q:H→*(V≃ₗ[ℝ]V))
    (hQ:∀(h:H)(v:V),Q h (P.J v)=P.J (Q h v)) :
    letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
    H→*(V≃ₗ[ℂ]V) := by
  letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
  exact
    { toFun := fun h↦nativeComplexLinearEquivOfCommutes P.J P.square_neg (Q h) (hQ h)
      map_one' := by
        apply LinearEquiv.ext
        intro v
        change Q 1 v=v
        rw [map_one Q]
        rfl
      map_mul' := by
        intro h k
        apply LinearEquiv.ext
        intro v
        change Q (h*k) v=Q h (Q k v)
        rw [map_mul Q]
        rfl }

theorem actualHermitianComplexRepresentation_eval
    (P:NativeCompatibleHermitianData V) (Q:H→*(V≃ₗ[ℝ]V))
    (hQ:∀(h:H)(v:V),Q h (P.J v)=P.J (Q h v)) (h:H) (v:V) :
    (actualHermitianComplexRepresentation P Q hQ h) v=Q h v := rfl

end Lift

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iᴛ" => 𝓘(ℝ,CircleProductModel I)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance activeAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- From the raw original action and literal symplectic form,
construct true new complex scalars, a positive Hermitian core on
the actual W, and a faithful complex representation of its full
stabilizer preserving this core. The imaginary part has the
original symplectic orientation. All smoothness assertions use
the original native operator norm, not an identified new norm. -/
theorem exists_actualOriginalNativeHermitianSlice
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    let U : Submodule ℝ E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(Qc:↥(ψ.stabilizer p)→*(W≃ₗ[ℂ]W)),
        U⊔W=Uᵒ[B] ∧ Disjoint U W ∧ P.B=B.restrict W ∧ Injective Qc ∧
        (∀(h:ψ.stabilizer p)(w:W),Qc h w=Q h w) ∧
        (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
        ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞ (fun c:T↦(Q (χ.symm c)).toContinuousLinearMap) ∧
        Continuous (fun h:ψ.stabilizer p↦(Q h).toContinuousLinearMap) ∧
        (∀(h:ψ.stabilizer p)(x y:W),nativeHermitianPairing P (Qc h x) (Qc h y)=nativeHermitianPairing P x y) ∧
        (∀x y:W,(nativeHermitianPairing P x y).im=Form.eval₂ Ω.form p x.val y.val) ∧
        finrank ℝ W=2*finrank ℂ W := by
  let B := actualNativeOrbitBilinear Ω.form p
  obtain ⟨W,Q,Jc,hUW,hD,hI,hQ,hB,hS,hCont,hJQ,hJ,_hJB,hSym,hPos⟩ :=
    exists_actualOriginalNativeCompatibleComplexSlice ψ p C χ hMark Ω μ hψ hμ hEff
  let P : NativeCompatibleHermitianData W :=
    { B:=B.restrict W
      J:=Jc
      alternating:=fun w↦actualNativeOrbitBilinear_alt Ω.form p w.val
      square_neg:=hJ
      compatible_symmetric:=hSym
      compatible_positive:=hPos }
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  let R : ↥(ψ.stabilizer p)→*(W≃ₗ[ℝ]W) :=
    { toFun:=fun h↦(Q h).toLinearEquiv
      map_one' := by rw [map_one Q];rfl
      map_mul' := fun h k↦by rw [map_mul Q];rfl }
  have hRJ (h:ψ.stabilizer p) (w:W) : R h (P.J w)=P.J (R h w) := (hJQ h w).symm
  let Qc := actualHermitianComplexRepresentation P R hRJ
  have hLift (h:ψ.stabilizer p) (w:W) : Qc h w=Q h w := rfl
  have hFaithful : Injective Qc := by
    intro h k he
    apply hI
    apply ContinuousLinearEquiv.ext
    funext w
    rw [←hLift,←hLift,he]
  refine ⟨W,Q,P,Qc,hUW,hD,rfl,hFaithful,hLift,hQ,hS,hCont,?_,?_,nativeJComplex_finrank P.J P.square_neg⟩
  · intro h x y
    rw [hLift,hLift]
    exact nativeHermitianPairing_invariant P (R h) (hB h) (hRJ h) x y
  · intro x y
    change actualNativeOrbitBilinear Ω.form p x.val y.val=_
    exact actualNativeOrbitBilinear_eval Ω.form p x.val y.val

#print axioms actualHermitianComplexRepresentation
#print axioms exists_actualOriginalNativeHermitianSlice
end CannasHarness.Chapter28ActualOriginalNativeHermitianSlice
