import CannasHarness.Chapter28ActualPrimitiveWeightLineAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualPrimitiveCircleWeightRate
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualPrimitiveWeightLineAction

theorem actualPeriodRay_complex_derivative :
    HasDerivAt (fun t:ℝ↦(Circle.exp (2*Real.pi*t):ℂ))
      (((2*Real.pi:ℝ):ℂ)*Complex.I) 0 := by
  have h := ((((hasDerivAt_id (0:ℝ)).const_mul (2*Real.pi)).ofReal_comp).mul_const Complex.I).cexp
  change HasDerivAt (fun t:ℝ↦Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)) _ 0
  simpa only [id_eq,mul_zero,zero_mul,mul_one,one_mul,Complex.ofReal_zero,Complex.exp_zero] using h

variable {I J K N E M:Type} [Fintype I] [Fintype K] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- Derive the signed infinitesimal frequency on the native original W,
for every vector of every complex weight line. The actual primitive
direction rotates only its own complex line; all vectors in the other
complex weight lines have zero derivative. -/
theorem actualMarkedPrimitiveCircleLinearization_weight_lines
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (W:Submodule ℝ E) (Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W)) (P:NativeCompatibleHermitianData W)
    {φ:K→↥(ψ.stabilizer p)→ₜ*Circle} {A:Matrix K I ℤ}
    (L:ActualIntegralSliceCharacterBasis χ φ A)
    (hQ:∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) :
    letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
    ∀ b:Basis K ℂ W,
      (∀(k:K)(h:ψ.stabilizer p),Q h (b k)=(L.fullPhase h k:ℂ) • b k) →
      ∀k:K,
        (∀ a:ℂ,actualMarkedCircleLinearization ψ p C χ hMark (L.primitive k) (a • b k : W).val=
          (2*Real.pi) • (P.J (a • b k)).val) ∧
        (∀ j:K,j≠k→∀a:ℂ,actualMarkedCircleLinearization ψ p C χ hMark (L.primitive k) (a • b j : W).val=0) := by
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  intro b hb k
  let R : ↥(ψ.stabilizer p)→*(W≃ₗ[ℝ]W) :=
    { toFun:=fun h↦(Q h).toLinearEquiv
      map_one':=by rw [map_one Q];rfl
      map_mul':=fun h l↦by rw [map_mul Q];rfl }
  let g := actualOriginalStockCircleLine (realIntegerLatticePoint (actualMarkedAmbientCocharacter C (L.primitive k)))
  let h := actualPrimitiveWeightPath L k
  let D (t:ℝ) : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action (g t)) p
  have hLine (t:ℝ) : (h t).val=g t := by
    change (χ.symm (actualOriginalStockCircleLine (realIntegerLatticePoint (L.primitive k)) t)).val=g t
    rw [hMark,actualMarkedAmbient_cocharacter_line]
  have hR (j:K) (a:ℂ) (t:ℝ) : D t (a • b j : W).val=
      ((L.fullPhase (h t) j:ℂ) • (a • b j) : W).val := by
    have hz := congrArg Subtype.val (actualWeightLineAction_scalar L P R b hb j (h t) a)
    change (Q (h t) (a • b j)).val=_ at hz
    rw [hQ,hLine] at hz
    exact hz
  constructor
  · intro a
    let w : W := a • b k
    let ev : ℂ→L[ℝ]E := (Complex.reCLM.smulRight w.val)+(Complex.imCLM.smulRight (P.J w).val)
    have hF : (fun t:ℝ↦D t w.val)=fun t:ℝ↦ev (Circle.exp (2*Real.pi*t):ℂ) := by
      funext t
      have hS := hR k a t
      change D t w.val=((L.fullPhase (actualPrimitiveWeightPath L k t) k:ℂ) • w : W).val at hS
      rw [actualPrimitiveWeightPath_phase_same,nativeJComplex_smul_formula] at hS
      exact hS
    have h1 := actualMarkedCircleLinearization_hasDerivAt ψ p C χ hMark (L.primitive k) w.val
    change HasDerivAt (fun t:ℝ↦D t w.val)
      (actualMarkedCircleLinearization ψ p C χ hMark (L.primitive k) w.val) 0 at h1
    have h2 := ev.hasFDerivAt.comp_hasDerivAt (0:ℝ) actualPeriodRay_complex_derivative
    have hm : ev (((2*Real.pi:ℝ):ℂ)*Complex.I)=(2*Real.pi) • (P.J w).val := by
      simp [ev,Complex.mul_re,Complex.mul_im]
    rw [hF] at h1
    exact h1.deriv.symm.trans (h2.deriv.trans hm)
  · intro j hj a
    let w : W := a • b j
    have hF : (fun t:ℝ↦D t w.val)=fun _ : ℝ↦w.val := by
      funext t
      have hS := hR j a t
      change D t w.val=((L.fullPhase (actualPrimitiveWeightPath L k t) j:ℂ) • w : W).val at hS
      simpa only [actualPrimitiveWeightPath_phase_other L hj,Circle.coe_one,one_smul] using hS
    have h1 := actualMarkedCircleLinearization_hasDerivAt ψ p C χ hMark (L.primitive k) w.val
    change HasDerivAt (fun t:ℝ↦D t w.val)
      (actualMarkedCircleLinearization ψ p C χ hMark (L.primitive k) w.val) 0 at h1
    rw [hF] at h1
    exact h1.deriv.symm.trans (hasDerivAt_const (0:ℝ) w.val).deriv

#print axioms actualPeriodRay_complex_derivative
#print axioms actualMarkedPrimitiveCircleLinearization_weight_lines
end CannasHarness.Chapter28ActualPrimitiveCircleWeightRate
