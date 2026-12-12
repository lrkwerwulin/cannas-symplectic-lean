import CannasHarness.Chapter28ActualWeightDualBasis
import CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerNativeRep
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
open CannasHarness.Chapter28ActualWeightDualBasis

variable {I K H : Type} [Fintype I] [Fintype K] [DecidableEq I] [Group H] [TopologicalSpace H]

/-- The weight and cocharacter lattices for the literal same full group H.
The original mark is not replaced by an unrelated isogenous torus. -/
structure ActualIntegralSliceCharacterBasis
    (χ : H≃*(I→Circle)) (φ : K→H→ₜ*Circle) (A : Matrix K I ℤ) where
  lattice : (I→ℤ)≃ₗ[ℤ](K→ℤ)
  lattice_literal : ∀ u:I→ℤ,lattice u=A.mulVecLin u
  realEquiv : (I→ℝ)≃ₗ[ℝ](K→ℝ)
  real_forward : ∀ x:I→ℝ,realEquiv x=actualIntegralCoordinateRealExtension lattice.toLinearMap x
  real_inverse : ∀ y:K→ℝ,realEquiv.symm y=actualIntegralCoordinateRealExtension lattice.symm.toLinearMap y
  fullPhase : H≃ₜ*(K→Circle)
  phase_literal : ∀ h:H,∀ k:K,fullPhase h k=φ k h
  period_forward : ∀ x:I→ℝ,fullPhase (χ.symm (actualTorusPeriodization x))=actualTorusPeriodization (realEquiv x)
  period_inverse : ∀ y:K→ℝ,χ (fullPhase.symm (actualTorusPeriodization y))=actualTorusPeriodization (realEquiv.symm y)
  weights : Basis K ℤ (Dual ℤ (I→ℤ))
  weight_literal : ∀ (k:K) (u:I→ℤ),weights k u=∑ i:I,A k i*u i
  primitive : Basis K ℤ (I→ℤ)
  dual_exact : ∀ k j:K,weights k (primitive j)=Pi.basisFun ℤ K j k
  primitive_phase : ∀ (k:K) (t:ℝ),
    fullPhase (χ.symm (actualTorusPeriodization (t • realIntegerLatticePoint (primitive k))))=
      actualTorusPeriodization (t • Pi.basisFun ℝ K k)
  primitive_exact_period : ∀ (k:K) (t:ℝ),
    χ.symm (actualTorusPeriodization (t • realIntegerLatticePoint (primitive k)))=1 ↔ ∃ z:ℤ,(z:ℝ)=t
  determinant_sign : ∀ e:I≃K,(A.submatrix e id).det=1 ∨ (A.submatrix e id).det= -1

def actualIntegralSliceCharacterBasisOfFrame
    (χ : H≃*(I→Circle)) (hχ : Continuous (χ : H→(I→Circle)))
    (hχs : Continuous (χ.symm : (I→Circle)→H))
    (φ : K→H→ₜ*Circle) (A : Matrix K I ℤ) (hRank : Fintype.card I=Fintype.card K)
    (hφ : ∀ (k:K) (h:H),φ k h=∏ i:I,(χ h i)^(A k i))
    (hA : Injective (actualWeightPhaseHom A)) :
    ActualIntegralSliceCharacterBasis χ φ A := by
  let L := actualWeightLatticeEquiv A hRank hA
  let R := actualIntegralCoordinateRealEquiv L
  let χC : H≃ₜ*(I→Circle) :=
    { toMulEquiv := χ, continuous_toFun := hχ, continuous_invFun := hχs }
  let F := χC.trans (actualWeightPhaseIso A hRank hA)
  have f_apply (h:H) : F h=actualWeightPhaseHom A (χ h) := rfl
  have hF (x:I→ℝ) : F (χ.symm (actualTorusPeriodization x))=actualTorusPeriodization (R x) := by
    rw [f_apply,χ.apply_symm_apply]
    exact (actualWeightLattice_real_period_both A hRank hA).1 x
  have hInverse (y:K→ℝ) : χ (F.symm (actualTorusPeriodization y))=actualTorusPeriodization (R.symm y) := by
    apply χ.symm.injective
    rw [χ.symm_apply_apply]
    apply F.injective
    rw [F.apply_symm_apply,hF,R.apply_symm_apply]
  refine { lattice := L, lattice_literal := actualWeightLatticeEquiv_apply A hRank hA
           realEquiv := R, real_forward := actualIntegralCoordinateRealEquiv_apply L
           real_inverse := actualIntegralCoordinateRealEquiv_symm_apply L
           fullPhase := F, phase_literal := ?_, period_forward := hF, period_inverse := hInverse
           weights := actualWeightDualBasis L, weight_literal := ?_
           primitive := actualWeightPrimitiveBasis L, dual_exact := actualWeightDualBasis_primitive L
           primitive_phase := ?_, primitive_exact_period := ?_, determinant_sign := ?_ }
  · intro h k
    exact (hφ k h).symm
  · intro k u
    rw [actualWeightDualBasis_apply,actualWeightLatticeEquiv_apply]
    rfl
  · intro k t
    rw [hF,actualWeightPrimitive_real]
  · intro k t
    constructor
    · intro ht
      have he := congrArg F ht
      rw [hF,map_one,actualWeightPrimitive_real] at he
      have hx := congrFun he k
      classical
      change periodOneCircle ((t • Pi.basisFun ℝ K k) k)=1 at hx
      rw [Pi.smul_apply,Pi.basisFun_apply,Pi.single_eq_same,smul_eq_mul,mul_one] at hx
      exact (actualPeriodOneCircle_eq_one_iff t).mp hx
    · rintro ⟨z,rfl⟩
      have hP : ((z:ℝ) • realIntegerLatticePoint (actualWeightPrimitiveBasis L k))=
          realIntegerLatticePoint (z • actualWeightPrimitiveBasis L k) := by
        funext i
        change (z:ℝ)*((actualWeightPrimitiveBasis L k i:ℤ):ℝ)=
          (((z*actualWeightPrimitiveBasis L k i):ℤ):ℝ)
        exact (Int.cast_mul _ _).symm
      rw [hP,actualTorusPeriodization_integer,map_one]
  · intro e
    exact actualWeightMatrix_reindex_det A L (actualWeightLatticeEquiv_apply A hRank hA) e

variable {J N E M:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

omit [Fintype K] [Group H] [TopologicalSpace H] in
/-- From the original effective toric action and an exact full stabilizer
mark, construct the genuine integral character basis on the same faithful
slice. No active face, outward normal or local comparison is assumed. -/
theorem exists_actualOriginalNativeSliceIntegralCharacterBasis
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N) :
    let O : Dɢ→ₗ[ℝ]E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(hK:Finite K)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        letI : Finite K := hK
        letI : Fintype K := Fintype.ofFinite K
        ∃ L : ActualIntegralSliceCharacterBasis χ φ A,
          O.range⊔W=O.range.orthogonalBilin B ∧ Disjoint O.range W ∧ P.B=B.restrict W ∧
          finrank ℂ W=Fintype.card I ∧
          (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
          (∀(k:K)(h:ψ.stabilizer p),Q h (b k)=(L.fullPhase h k:ℂ) • b k) ∧
          (∀(k:K)(t:ℝ),(χ.symm (actualTorusPeriodization (t • realIntegerLatticePoint (L.primitive k)))).val=
            actualMarkedActiveDiskMonomial C (actualTorusPeriodization (t • realIntegerLatticePoint (L.primitive k)))) := by
  obtain ⟨W,Q,P,K,b,φ,A,hUW,hD,hB,hFin,hQ,hRep,hφ,hA,_hR,_hC,hC,hCard⟩ :=
    exists_actualOriginalNativeIntegerFrame_sameStabilizerDimension ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hFin
  letI : Fintype K := Fintype.ofFinite K
  have hRank : Fintype.card I=Fintype.card K := hCard.symm.trans Nat.card_eq_fintype_card
  let E := actualOriginalFullStabilizerMarkHomeomorph ψ p C χ hMark
  let L := actualIntegralSliceCharacterBasisOfFrame χ E.symm.continuous E.continuous φ A hRank hφ hA
  refine ⟨W,Q,P,K,hFin,b,φ,A,L,hUW,hD,hB,hC,hQ,?_,?_⟩
  · intro k h
    rw [L.phase_literal]
    exact hRep k h
  · intro k t
    exact hMark _

#print axioms actualIntegralSliceCharacterBasisOfFrame
#print axioms exists_actualOriginalNativeSliceIntegralCharacterBasis
end CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
