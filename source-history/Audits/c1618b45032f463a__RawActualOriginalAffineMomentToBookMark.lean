import CannasHarness.Chapter28ActualOriginalAffineMomentToBookMark

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff BigOperators
namespace RawActualOriginalAffineMomentToBookMark
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockActiveLineFromNativeMax
open CannasHarness.Chapter28ActualFullPhasePeriodReadout
open CannasHarness.Chapter28ActualOriginalAffineMomentToBookMark
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]
local instance nativeAtlas : ChartedSpace (CircleProductModel Unit) (Unit→Circle) :=
  standardCircleProductChartedSpace Unit
local instance nativeLie : LieGroup 𝓘(ℝ,CircleProductModel Unit) ∞ (Unit→Circle) :=
  standardCircleProductLieGroup Unit

variable (ψ : SmoothAction (CircleProductModel Unit) (Unit→Circle) E M)
  (Ω : SymplecticForm E M) (μ : M→(CircleProductModel Unit)→L[ℝ]ℝ)
  (hμ : IsMomentMap ψ Ω μ) (p:M)
variable (χ : ψ.stabilizer p≃*(Unit→Circle))
variable (hCal:ActualFullPhaseCalibration (ψ.stabilizer p) χ
  (LinearMap.id : (Unit→ℝ)→ₗ[ℝ](Unit→ℝ)))
variable (normal:A→(Unit→ℝ)) (bound:A→ℝ) (rows:Finset A) (idx:Unit→A)
variable (hImage:range (actualStockMarkedMomentCovector μ)=finiteHalfspacePolytope normal bound rows)
variable (hConn:IsPreconnected (μ ⁻¹' {μ p}))
variable (B:Basis (Unit⊕Fin 0) ℤ (Unit→ℤ)) (R:Basis (Unit⊕Fin 0) ℝ (Unit→ℝ))
variable (hR:∀j,realIntegerLatticePoint (B j)=R j)
variable (C : OpenPartialHomeomorph (Unit×((Fin 0→ℝ)×(Unit→ℂ))) M)
variable (hAxis:∀g:Unit,(g,0,0)∈C.source)
variable (hCtr:∀g:Unit,C (g,0,0)=p)

private def Q (w:Unit→ℂ) : (Unit→ℝ)→L[ℝ]ℝ :=
  (-(Real.pi*Complex.normSq (w ())))•ContinuousLinearMap.proj ()

private theorem hQ : Continuous Q :=
  (continuous_const.mul (Complex.continuous_normSq.comp (continuous_apply ()))).neg.smul continuous_const
private theorem hQ0 : Q 0=0 := by simp [Q]
private theorem hQRead (w:Unit→ℂ) (a:Unit→ℤ) :
    Q w (realIntegerLatticePoint a)=
      -(Real.pi*∑i:Unit,(a i:ℝ)*Complex.normSq (w i)) := by
  simp [Q,realIntegerLatticePoint]
  ring

local notation "m" => actualStockMarkedMomentCovector μ
include hμ hCal hImage hConn hR hAxis hCtr in
/-- An original one-active-weight affine chart with genuine signed
π scale: no normalized mixed chart or signed support is supplied.
The actual primitive row is exactly the positive unit column,
rather than merely proportional or absolute value. -/
theorem raw_native_affine_positive_primitive
    (hIdx:∀i:Unit,idx i∈rows) (hAct:∀i:Unit,m p (normal (idx i))=bound (idx i))
    (hRow:∀i:Unit,R (Sum.inl i)=normal (idx i))
    (hCover:∀a∈rows,m p (normal a)=bound a→a∈range idx)
    (hM:∀z∈C.source,m (C z)-m p=Q z.2.2) :
    B (Sum.inl ())=(Pi.basisFun ℤ Unit) () := by
  let r : Unit→*(Unit→Circle) := 1
  have hCenter (g:Unit) : C (g,0,0)=ψ.action (r g) p := (hCtr g).trans (ψ.one p).symm
  obtain ⟨e,he,_⟩ := actualOriginalNativeAffine_bookActiveMark ψ Ω μ hμ p χ
    (LinearMap.id : (Unit→ℝ)→ₗ[ℝ](Unit→ℝ)) (LinearMap.id : (Unit→ℤ)→ₗ[ℤ](Unit→ℤ))
    hCal (fun _↦rfl) normal bound rows hImage hConn B R hR idx C r
    (ContinuousLinearEquiv.refl ℝ (Fin 0→ℝ)) (ContinuousLinearEquiv.refl ℝ (Unit→ℂ))
    0 Q (fun j:Fin 0↦Fin.elim0 j) Real.pi hIdx hAct hRow hCover
    hQ hQ0 Real.pi_pos hAxis hCenter
    (fun z hz↦by simpa only [zero_apply,zero_add] using hM z hz)
    (fun _ j↦Fin.elim0 j) (fun _ _↦rfl) (fun w a↦hQRead w a)
  have hj : e ()=() := Subsingleton.elim _ _
  simpa only [LinearMap.id_apply,hj] using he ()

end RawActualOriginalAffineMomentToBookMark

#print axioms CannasHarness.Chapter28ActualOriginalAffineMomentToBookMark.actualOriginalNativeAffine_bookActiveMark
#print axioms RawActualOriginalAffineMomentToBookMark.raw_native_affine_positive_primitive

