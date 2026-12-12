import CannasHarness.Chapter28NativeProductZeroSection

/-! FULL constructed coupling tensor along the actual original zero
orbit. The group-group and group-slice slots are proved, not omitted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCouplingZeroTensor
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualCouplingParameterSlots
open CannasHarness.Chapter28ProductExteriorParameterSlots
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductZeroSection
open CannasHarness.Chapter28NativeBasicTwoTensors

section AlternatingProduct
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
/-- Exact decomposition of an alternating two-tensor into all four
product slots, with the mixed sign explicit. -/
theorem tensorTwo_full_product_split (A : (V×W) [⋀^Fin 2]→L[ℝ] ℝ) (u v : V×W) :
    A ![u,v] = A ![(u.1,0),(v.1,0)] + A ![(u.1,0),(0,v.2)] -
      A ![(v.1,0),(0,u.2)] + A ![(0,u.2),(0,v.2)] := by
  have hAdd (a b c : V×W) : A ![a+b,c] = A ![a,c]+A ![b,c] := by
    exact congrArg (fun B : (V×W) [⋀^Fin 1]→L[ℝ] ℝ ↦ B ![c]) (map_add A.curryLeft a b)
  have hRight (a b c : V×W) : A ![a,b+c] = A ![a,b]+A ![a,c] := by
    rw [tensorTwo_skew A a (b+c),hAdd,tensorTwo_skew A b a,tensorTwo_skew A c a]
    ring
  have hU : u = (u.1,0)+(0,u.2) := by ext <;> simp
  have hV : v = (v.1,0)+(0,v.2) := by ext <;> simp
  calc
    A ![u,v] = A ![(u.1,0)+(0,u.2),(v.1,0)+(0,v.2)] := congrArg₂ (fun a b ↦ A ![a,b]) hU hV
    _ = _ := by
      rw [hAdd,hRight,hRight,tensorTwo_skew A (0,u.2) (v.1,0)]
      ring
end AlternatingProduct

variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p) (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local instance productCharts : ChartedSpace X (G×Fiber) := nativeProductChartedSpace (D := D) (G := G) (S := Fiber)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Actual coefficient zero, including its genuine quadratic term. -/
theorem actualProductMomentum_zero (B : LinearMap.BilinForm ℝ E) : actualProductMomentum F B W 0 = 0 := by
  change (0 : AnnK).val + (actualSliceQuadraticMomentum F B W (0 : W)).comp (nativeKernelProjection ψ p) = 0
  rw [actualSliceQuadraticMomentum_zero]
  ext a
  simp

variable (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)

include hW ha homega in
/-- The genuine quadratic slice term has zero first derivative at the
zero orbit, in the actual continuous coefficient space. -/
theorem actualProductMomentum_slice_zero_derivative (w : W) (a : D) :
    fderiv ℝ (actualProductMomentum F (omega p) W) 0 (0,w) a = 0 := by
  have hm := actualProductMomentum_smooth F (omega p) W hW
  have hEmb : HasFDerivAt (fun v : W ↦ ((0 : AnnK),v)) (ContinuousLinearMap.inr ℝ AnnK W) 0 :=
    by
      have h := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := W) (F := Fiber) (x := (0 : W))
        (ContinuousLinearMap.inr ℝ AnnK W)
      exact h
  have hComp := (((hm.differentiable (by simp)).differentiableAt).hasFDerivAt.comp (0 : W) hEmb).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (x := (0 : W)) a)
  have hEval := congrArg (fun A : W →L[ℝ] ℝ ↦ A w) hComp.fderiv
  have hEval' : fderiv ℝ (fun v : W ↦ actualProductMomentum F (omega p) W (0,v) a) 0 w =
      fderiv ℝ (actualProductMomentum F (omega p) W) 0 (0,w) a := by
    convert! (show fderiv ℝ (fun v : W ↦ actualProductMomentum F (omega p) W (0,v) a) 0 w =
      fderiv ℝ (actualProductMomentum F (omega p) W) ((0 : AnnK),(0 : W)) (0,w) a from by simpa using hEval) using 1
  have hQuad := actualSliceQuadraticMomentum_native_hamiltonian F omega ha homega W hW
    (nativeKernelProjection ψ p a) 0 w
  rw [mfderiv_eq_fderiv] at hQuad
  have hFun : (fun v : W ↦ actualProductMomentum F (omega p) W (0,v) a) =
      (fun v : W ↦ actualSliceQuadraticMomentum F (omega p) W v (nativeKernelProjection ψ p a)) := by
    funext v
    change (0 : AnnK).val a + actualSliceQuadraticMomentum F (omega p) W v (nativeKernelProjection ψ p a) = _
    simp
  rw [hFun] at hEval'
  have hZero : omega p (actualInfinitesimalSlice F W hW (nativeKernelProjection ψ p a) 0).val w.val = 0 := by
    simp
  exact hEval'.symm.trans (hQuad.trans hZero)

include hW ha homega in
/-- Every parameter derivative at zero is its LITERAL ann covector. -/
theorem actualProductMomentum_zero_derivative (s : Fiber) :
    fderiv ℝ (actualProductMomentum F (omega p) W) 0 s = s.1.val := by
  have hSum : s = (s.1,0)+(0,s.2) := by ext <;> simp
  have hCov := actualProductMomentum_covector_derivative F W hW (omega p) 0 s.1
  apply ContinuousLinearMap.ext
  intro a
  have hSplit := congrArg (fun t : Fiber ↦ fderiv ℝ (actualProductMomentum F (omega p) W) 0 t a) hSum
  exact hSplit.trans (by
    rw [map_add]
    change fderiv ℝ (actualProductMomentum F (omega p) W) 0 (s.1,0) a +
      fderiv ℝ (actualProductMomentum F (omega p) W) 0 (0,s.2) a = s.1.val a
    rw [hCov,actualProductMomentum_slice_zero_derivative F W hW omega ha homega,add_zero])

include hW in
/-- No missing group-group term at the actual zero orbit. -/
theorem actualProductCouplingTwoForm_zero_group (B : LinearMap.BilinForm ℝ E) (hB : B.IsAlt)
    (g : G) (u v : D) : actualProductCouplingTwoForm W F B (g,0) ![(u,0),(v,0)] = 0 := by
  letI : FiniteDimensional ℝ Fiber := inferInstance
  have hA := nativeProductLeftPotential_exterior_group_zero (G := G)
    (actualProductMomentum F B W) (actualProductMomentum_smooth F B W hW)
    (actualProductMomentum_zero F W B) g u v
  have hForm := congrArg (fun A : Form X (G×Fiber) 2 ↦ A (g,0) ![(u,0),(v,0)])
    (actualProductCouplingTwoForm_formula W F B hW)
  change actualProductCouplingTwoForm W F B (g,0) ![(u,0),(v,0)] =
    actualProductSliceTwoForm (ψ := ψ) (p := p) W B (g,0) ![(u,0),(v,0)] -
      (nativeProductLeftPotential (actualProductMomentum F B W)).exteriorDerivative (g,0) ![(u,0),(v,0)] at hForm
  rw [actualProductSliceTwoForm_apply W B hB,hA] at hForm
  simpa using hForm

include hW ha homega in
/-- Exact mixed zero-orbit slot in ANY parameter direction, including W. -/
theorem actualProductCouplingTwoForm_zero_mixed (g : G) (u : D) (s : Fiber) :
    actualProductCouplingTwoForm W F (omega p) (g,0) ![(u,0),(0,s)] = s.1.val (nativeLeftCoframe (D := D) g u) := by
  have hA := nativeProductLeftPotential_exterior_parameter (G := G)
    (actualProductMomentum F (omega p) W) (actualProductMomentum_smooth F (omega p) W hW) (g,0) (u,0) s
  rw [actualProductMomentum_zero_derivative F W hW omega ha homega] at hA
  have hForm := congrArg (fun A : Form X (G×Fiber) 2 ↦ A (g,0) ![(u,0),(0,s)])
    (actualProductCouplingTwoForm_formula W F (omega p) hW)
  change actualProductCouplingTwoForm W F (omega p) (g,0) ![(u,0),(0,s)] =
    actualProductSliceTwoForm (ψ := ψ) (p := p) W (omega p) (g,0) ![(u,0),(0,s)] -
      (nativeProductLeftPotential (actualProductMomentum F (omega p) W)).exteriorDerivative (g,0) ![(u,0),(0,s)] at hForm
  rw [actualProductSliceTwoForm_apply W (omega p) ha,hA] at hForm
  simpa using hForm

include hW ha homega in
/-- WHOLE source tangent fiber: the true signed cotangent-plus-slice
formula, not merely a restriction to vectors tangent to the orbit. -/
theorem actualProductCouplingTwoForm_zero_full (g : G) (u v : X) :
    actualProductCouplingTwoForm W F (omega p) (g,0) ![u,v] =
      v.2.1.val (nativeLeftCoframe (D := D) g u.1) -
        u.2.1.val (nativeLeftCoframe (D := D) g v.1) + omega p u.2.2.val v.2.2.val := by
  let A : X [⋀^Fin 2]→L[ℝ] ℝ := actualProductCouplingTwoForm W F (omega p) (g,0)
  have h := tensorTwo_full_product_split (V := D) (W := Fiber) A u v
  have hG : A ![(u.1,0),(v.1,0)] = 0 := actualProductCouplingTwoForm_zero_group F W hW (omega p) ha g u.1 v.1
  have hM1 : A ![(u.1,0),(0,v.2)] = v.2.1.val (nativeLeftCoframe (D := D) g u.1) :=
    actualProductCouplingTwoForm_zero_mixed F W hW omega ha homega g u.1 v.2
  have hM2 : A ![(v.1,0),(0,u.2)] = u.2.1.val (nativeLeftCoframe (D := D) g v.1) :=
    actualProductCouplingTwoForm_zero_mixed F W hW omega ha homega g v.1 u.2
  have hP : A ![(0,u.2),(0,v.2)] = omega p u.2.2.val v.2.2.val :=
    actualProductCouplingTwoForm_parameters F W hW (omega p) ha (g,0) u.2 v.2
  rw [hG,hM1,hM2,hP,zero_add] at h
  exact h

end CannasHarness.Chapter28ActualCouplingZeroTensor
