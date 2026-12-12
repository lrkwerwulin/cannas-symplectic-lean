import CannasHarness.Chapter28ActualMarkedCircleMomentHessian
import CannasHarness.Chapter28ActualPrimitiveCircleWeightRate

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module Set
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSignedPrimitiveWeightHessian
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualMarkedCircleMomentHessian
open CannasHarness.Chapter28ActualPrimitiveCircleWeightRate

variable {I J K N E M:Type} [Fintype I] [Fintype K] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The actual original Hessian, on each primitive's own real
two-plane in W, is negative definite in the book's positive
Hamiltonian convention. All vectors on each other complex
weight line belong to its full Hessian kernel. -/
theorem actualSignedPrimitiveWeightHessian
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ)
    (W:Submodule ℝ E) (Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W)) (P:NativeCompatibleHermitianData W)
    {φ:K→↥(ψ.stabilizer p)→ₜ*Circle} {A:Matrix K I ℤ}
    (L:ActualIntegralSliceCharacterBasis χ φ A)
    (hB:P.B=(actualNativeOrbitBilinear Ω.form p).restrict W)
    (hQ:∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) :
    letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
    ∀ b:Basis K ℂ W,
      (∀(k:K)(h:ψ.stabilizer p),Q h (b k)=(L.fullPhase h k:ℂ) • b k) →
      ∃ e:PartialDiffeomorph Iₘ Iₘ M E ∞, p∈e.source ∧ e p=0 ∧ e.symm 0=p ∧
        (mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E ∧
        ∀ k:K,
          let f := fun y:E↦μ (e.symm y) (actualMarkedAmbientCircleVelocity C (L.primitive k))
          (∀ a:ℂ,let w:W:=a • b k
            fderiv ℝ (fderiv ℝ f) 0 w.val w.val= -(2*Real.pi)*P.B w (P.J w)) ∧
          (∀ a:ℂ,a≠0→let w:W:=a • b k
            fderiv ℝ (fderiv ℝ f) 0 w.val w.val<0) ∧
          (∀ j:K,j≠k→∀ a:ℂ,∀v:E,
            fderiv ℝ (fderiv ℝ f) 0 (a • b j : W).val v=0) := by
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  intro b hb
  obtain ⟨e,hp,he0,h0,hInv,_hdf,hess⟩ :=
    exists_actualOriginalMarkedCircleMomentHessian ψ p C χ hMark Ω μ hμ
  have hRates := actualMarkedPrimitiveCircleLinearization_weight_lines ψ p C χ hMark W Q P L hQ b hb
  refine ⟨e,hp,he0,h0,hInv,?_⟩
  intro k
  let f := fun y:E↦μ (e.symm y) (actualMarkedAmbientCircleVelocity C (L.primitive k))
  have hDiag (a:ℂ) : let w:W:=a • b k
      fderiv ℝ (fderiv ℝ f) 0 w.val w.val= -(2*Real.pi)*P.B w (P.J w) := by
    dsimp only
    rw [hess,(hRates k).1,←actualNativeOrbitBilinear_eval,map_smul]
    change (2*Real.pi)*((actualNativeOrbitBilinear Ω.form p).restrict W) (P.J (a • b k)) (a • b k)=_
    rw [←hB,nativeCompatible_J_left]
    ring
  refine ⟨hDiag,?_,?_⟩
  · intro a ha
    let w : W := a • b k
    have hw : w≠0 := smul_ne_zero ha (b.ne_zero k)
    have hpos := P.compatible_positive w hw
    change fderiv ℝ (fderiv ℝ f) 0 w.val w.val<0
    have hEq : fderiv ℝ (fderiv ℝ f) 0 w.val w.val= -(2*Real.pi)*P.B w (P.J w) := hDiag a
    rw [hEq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (by norm_num) Real.pi_pos)) hpos
  · intro j hj a v
    rw [hess,(hRates k).2 j hj,←actualNativeOrbitBilinear_eval,map_zero,LinearMap.zero_apply]

variable [T2Space M] [PreconnectedSpace M]

omit [Fintype K] in
/-- Raw-original geometric corollary: the primitive circles and their
strictly negative Hessian directions exist on the actual native symplectic
slice. The original toric hypotheses are used; no supplied weights,
Hessian, extrema or book facets. -/
theorem exists_actualOriginalSignedPrimitiveWeightHessian
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(hK:Finite K)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        letI : Finite K := hK
        letI : Fintype K := Fintype.ofFinite K
        ∃ (L:ActualIntegralSliceCharacterBasis χ φ A) (e:PartialDiffeomorph Iₘ Iₘ M E ∞),
          p∈e.source ∧ e p=0 ∧ e.symm 0=p ∧
          (mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E ∧
          ∀ k:K,
            let f := fun y:E↦μ (e.symm y) (actualMarkedAmbientCircleVelocity C (L.primitive k))
            (∀ a:ℂ,a≠0→let w:W:=a • b k
              fderiv ℝ (fderiv ℝ f) 0 w.val w.val<0) ∧
            (∀ j:K,j≠k→∀ a:ℂ,∀v:E,
              fderiv ℝ (fderiv ℝ f) 0 (a • b j : W).val v=0) := by
  obtain ⟨W,Q,P,K,hK,b,φ,A,L,_hUW,_hD,hB,_hW,hQ,hPhase,_hAmbient⟩ :=
    exists_actualOriginalNativeSliceIntegralCharacterBasis ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨e,hp,he0,h0,hInv,hSigned⟩ :=
    actualSignedPrimitiveWeightHessian ψ p C χ hMark Ω μ hμ W Q P L hB hQ b hPhase
  exact ⟨W,P,K,hK,b,φ,A,L,e,hp,he0,h0,hInv,fun k↦(hSigned k).2⟩

#print axioms actualSignedPrimitiveWeightHessian
#print axioms exists_actualOriginalSignedPrimitiveWeightHessian
end CannasHarness.Chapter28ActualSignedPrimitiveWeightHessian
