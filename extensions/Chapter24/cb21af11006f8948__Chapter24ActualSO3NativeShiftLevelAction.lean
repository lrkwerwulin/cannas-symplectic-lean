import CannasHarness.Chapter24ActualSO3NativeShiftLevelInclusion

/-! Cannas da Silva §24.4 (printed p. 150; PDF p. 158:b002).
The actual SO(3) action in two genuine local shifted-zero coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000

noncomputable section
open Set Filter Function Matrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftLevelAction

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3CotangentJoint
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3CoadjointOrbitAction
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularRadiusLevelChart Chapter24ActualSO3NativeShiftedZeroChart
  Chapter24ActualSO3NativeShiftRegular Chapter24ActualSO3NativeShiftLevelInclusion

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0} {q r : NativeCotangent}
variable {hq : 0 < actualAngularRadiusSquare q} {hr : 0 < actualAngularRadiusSquare r}
local notation "KSrc" => (ActualAngularRadiusKernel q)
local notation "KDst" => (ActualAngularRadiusKernel r)
local notation "TShift" => (ActualShiftTangent x)
local notation "ModelDst" => (ActualShiftedNormalChartModel r x)
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IKSrc" => (𝓘(ℝ,ActualAngularRadiusKernel q))
local notation "IKDst" => (𝓘(ℝ,ActualAngularRadiusKernel r))
local notation "IFDst" => (𝓘(ℝ,ActualShiftedNormalChartModel r x))
local notation "IL" => (ModelWithCorners.prod IG IKSrc)

local instance levelActionKernelNormed (w : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel w) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential w).ker
local instance levelActionKernelSpace (w : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel w) :=
  Submodule.normedSpace (actualAngularRadiusDifferential w).ker
local instance levelActionRadiusModelSpace (w : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusLevelModel w) := Prod.normedSpace
local instance levelActionNormalModelSpace (w : NativeCotangent) (a : Position) :
    NormedSpace ℝ (ActualShiftedNormalChartModel w a) := Prod.normedSpace

def actualShiftLevelMoved (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    G × KSrc → ActualShiftSpace x :=
  fun s => actualNativeShiftAction s.1 (actualShiftedSliceInclusion A B g s.2)

private theorem actualShiftLevelLift_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IL (ModelWithCorners.prod IG IS) ∞
      (Prod.map (@id G) (actualShiftedSliceInclusion A B g))
      (Set.univ ×ˢ actualShiftedSliceWindow A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  have hI : ContMDiffOn IG IG ∞ (@id G) Set.univ := contMDiff_id.contMDiffOn
  have hf : ContMDiffOn IKSrc IS ∞ (actualShiftedSliceInclusion A B g)
      (actualShiftedSliceWindow A B g) := actualShiftedSliceInclusion_smooth A B g
  exact ContMDiffOn.prodMap (I := IG) (I' := IG) (J := IKSrc) (J' := IS) hI hf

private theorem actualShiftLevelMoved_smooth_product
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IL IS ∞ (actualShiftLevelMoved A B g)
      (Set.univ ×ˢ actualShiftedSliceWindow A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  let L : G × KSrc → G × ActualShiftSpace x := Prod.map id (actualShiftedSliceInclusion A B g)
  let α : G × ActualShiftSpace x → ActualShiftSpace x := fun s => actualNativeShiftAction s.1 s.2
  let U : Set (G × KSrc) := Set.univ ×ˢ actualShiftedSliceWindow A B g
  have ha : ContMDiff (ModelWithCorners.prod IG IS) IS ∞ α := actualNativeShiftAction_smooth A
  have hp : ContMDiffOn IL (ModelWithCorners.prod IG IS) ∞ L U :=
    actualShiftLevelLift_smooth A B g
  change ContMDiffOn IL IS ∞ (α ∘ L) U
  exact ContMDiff.comp_contMDiffOn (I := IL) (I' := ModelWithCorners.prod IG IS) (I'' := IS)
    (f := L) (g := α) ha hp

private theorem actualShiftLevelMoved_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IL IS ∞ (actualShiftLevelMoved A B g)
      (Prod.snd ⁻¹' actualShiftedSliceWindow A B g) := by
  letI := actualCoadjointRotatedChartedSpace A
  apply (actualShiftLevelMoved_smooth_product A B g).mono
  intro s hs
  exact ⟨mem_univ s.1,hs⟩

/-- The domain is exactly the original source slice window and the actual
moved point lying in the given target's true ambient chart source. -/
def actualShiftLevelActionDomain (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (C : ActualAngularRadiusRegularChart r hr)
    (g k : G) : Set (G × KSrc) :=
  (Prod.snd ⁻¹' actualShiftedSliceWindow A B g) ∩
    (actualShiftLevelMoved A B g) ⁻¹' (actualNativeShiftedZeroChart A C k).source

theorem actualShiftLevelActionDomain_open (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (C : ActualAngularRadiusRegularChart r hr)
    (g k : G) :
    IsOpen (actualShiftLevelActionDomain A B C g k) := by
  letI := actualCoadjointRotatedChartedSpace A
  have hm := (actualShiftLevelMoved_smooth A B g).continuousOn
  exact hm.isOpen_inter_preimage ((actualShiftedSliceWindow_open A B g).preimage continuous_snd)
    (actualNativeShiftedZeroChart A C k).open_source

/-- Genuine target-level coordinate of the original moved point, with the
zero normal coordinates dropped. Its intended domain is the open set above. -/
def actualShiftLevelLocalAction (A : NativeSO3CoadjointSpherePatch x hx)
    (B : ActualAngularRadiusRegularChart q hq) (C : ActualAngularRadiusRegularChart r hr)
    (g k : G) : G × KSrc → KDst :=
  fun s => (actualNativeShiftedZeroChart A C k (actualShiftLevelMoved A B g s)).1.2

/-- The two actual zero-slice charts intertwine this coordinate map with the
literal native action on the full original shifted product. -/
theorem actualShiftLevelLocalAction_lands_and_intertwines
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (C : ActualAngularRadiusRegularChart r hr) (g k : G)
    (hb : actualAngularRadiusSquare q = inner ℝ x x)
    (hc : actualAngularRadiusSquare r = inner ℝ x x)
    (s : G × KSrc) (hs : s ∈ actualShiftLevelActionDomain A B C g k) :
    actualShiftLevelLocalAction A B C g k s ∈ actualShiftedSliceWindow A C k ∧
    actualShiftedSliceInclusion A C k (actualShiftLevelLocalAction A B C g k s) =
      actualNativeShiftAction s.1 (actualShiftedSliceInclusion A B g s.2) := by
  let N := actualNativeShiftedZeroChart A C k
  let m := actualShiftLevelMoved A B g s
  let v := actualShiftLevelLocalAction A B C g k s
  have hS : s.2 ∈ actualShiftedSliceWindow A B g := hs.1
  have hm : m ∈ N.source := hs.2
  have hz : actualNativeShiftMoment m = 0 := by
    change actualNativeShiftMoment (actualNativeShiftAction s.1 (actualShiftedSliceInclusion A B g s.2)) = 0
    rw [actualNativeShiftMoment_equivariant,actualShiftedSliceInclusion_zero A B g hb s.2 hS]
    apply ContinuousLinearMap.ext
    intro X
    rfl
  have hN := (actualNativeShiftedZeroChart_zero_iff A C k hc m hm).mp hz
  have hE : actualShiftedSliceLinear r x v = N m := by
    rw [actualShiftedSliceLinear_apply]
    exact Prod.ext (Prod.ext hN.1.symm rfl) hN.2.symm
  refine ⟨?_,?_⟩
  · change actualShiftedSliceLinear r x v ∈ N.target
    rw [hE]
    exact N.map_source hm
  · change N.symm (actualShiftedSliceLinear r x v) = m
    rw [hE,N.left_inv hm]

theorem actualShiftLevelLocalAction_smooth
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (C : ActualAngularRadiusRegularChart r hr) (g k : G) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiffOn IL IKDst ∞ (actualShiftLevelLocalAction A B C g k)
      (actualShiftLevelActionDomain A B C g k) := by
  letI := actualCoadjointRotatedChartedSpace A
  let N := actualNativeShiftedZeroChart A C k
  let m := actualShiftLevelMoved A B g
  let U := actualShiftLevelActionDomain A B C g k
  let Q : ModelDst →L[ℝ] KDst :=
    (ContinuousLinearMap.snd ℝ ℝ KDst).comp
      (ContinuousLinearMap.fst ℝ (ActualAngularRadiusLevelModel r) (OrthogonalPlane x))
  have hm : ContMDiffOn IL IS ∞ m U :=
    (actualShiftLevelMoved_smooth A B g).mono (fun _ hp => hp.1)
  have hN : ContMDiffOn IL IFDst ∞ ((N : ActualShiftSpace x → ModelDst) ∘ m) U :=
    (actualNativeShiftedZeroChart_smooth A C k).comp hm (fun _ hp => hp.2)
  have hQ : ContDiff ℝ ∞ (Q : ModelDst → KDst) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ModelDst) (F := KDst) Q
  have hQM : ContMDiff IFDst IKDst ∞ (Q : ModelDst → KDst) := hQ.contMDiff
  exact hQM.comp_contMDiffOn hN

#print axioms actualShiftLevelActionDomain_open
#print axioms actualShiftLevelLocalAction_lands_and_intertwines
#print axioms actualShiftLevelLocalAction_smooth


/-- The genuine derivative of the original diagonal orbit map. The chart on
its orbit factor is the same accepted native atlas as in the local slice. -/
def actualShiftLevelOrbitDerivative (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftSpace x) (h : G) : Skew →L[ℝ] TShift :=
  letI := actualCoadjointRotatedChartedSpace A
  mfderiv IG IS (fun j : G => actualNativeShiftAction j z) h

def actualShiftLevelLocalOrbitDerivative
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (C : ActualAngularRadiusRegularChart r hr) (g k h : G) (u : KSrc) : Skew →L[ℝ] KDst :=
  mfderiv IG IKDst (fun j : G => actualShiftLevelLocalAction A B C g k (j,u)) h

/-- Within each actual open action domain, the derivative of the original
native diagonal orbit map factors through the actual target zero-slice
inclusion derivative, with the local coordinate orbit derivative explicitly. -/
theorem actualShiftLevelOrbitDerivative_factor
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (C : ActualAngularRadiusRegularChart r hr) (g k h : G)
    (hb : actualAngularRadiusSquare q = inner ℝ x x)
    (hc : actualAngularRadiusSquare r = inner ℝ x x) (u : KSrc)
    (hs : (h,u) ∈ actualShiftLevelActionDomain A B C g k) :
    actualShiftLevelOrbitDerivative A (actualShiftedSliceInclusion A B g u) h =
      (actualShiftedSliceDerivative A C k (actualShiftLevelLocalAction A B C g k (h,u))).comp
        (actualShiftLevelLocalOrbitDerivative A B C g k h u) := by
  letI := actualCoadjointRotatedChartedSpace A
  let S : G → G × KSrc := fun j => (j,u)
  let a := actualShiftLevelLocalAction A B C g k
  let U := actualShiftLevelActionDomain A B C g k
  let f := actualShiftedSliceInclusion A C k
  let z := actualShiftedSliceInclusion A B g u
  let α : G → ActualShiftSpace x := fun j => actualNativeShiftAction j z
  have hI : ContMDiff IG IG ∞ (@id G) := contMDiff_id
  have hU : ContMDiff IG IKSrc ∞ (fun _ : G => u) := contMDiff_const
  have hS : ContMDiff IG IL ∞ S := hI.prodMk hU
  have hs' : S h ∈ U := hs
  have hOpen : IsOpen U := actualShiftLevelActionDomain_open A B C g k
  have hA : ContMDiffAt IL IKDst ∞ a (S h) :=
    (actualShiftLevelLocalAction_smooth A B C g k (S h) hs').contMDiffAt (hOpen.mem_nhds hs')
  have hAAt : ContMDiffAt IG IKDst ∞ (a ∘ S) h :=
    hA.comp h (hS h)
  have hTgt : (a ∘ S) h ∈ actualShiftedSliceWindow A C k :=
    (actualShiftLevelLocalAction_lands_and_intertwines A B C g k hb hc (h,u) hs).1
  have hF : MDifferentiableAt IKDst IS f ((a ∘ S) h) :=
    ((actualShiftedSliceInclusion_smooth A C k _ hTgt).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ((actualShiftedSliceWindow_open A C k).mem_nhds hTgt)
  have hLoc : (f ∘ (a ∘ S)) =ᶠ[𝓝 h] α := by
    filter_upwards [(hOpen.preimage hS.continuous).mem_nhds hs'] with j hj
    exact (actualShiftLevelLocalAction_lands_and_intertwines A B C g k hb hc (j,u) hj).2
  have hEq := Filter.EventuallyEq.mfderiv_eq (I := IG) (I' := IS) hLoc
  have he := mfderiv_comp (I := IG) (I' := IKDst) (I'' := IS)
    (f := a ∘ S) (g := f) h hF (hAAt.mdifferentiableAt (by simp))
  exact hEq.symm.trans he

private theorem nativeShiftAction_one (z : ActualShiftSpace x) :
    actualNativeShiftAction (1 : G) z = z := by
  letI := actualOrbitMulAction x
  refine Prod.ext (nativeCotangentRotation_one z.1) ?_
  change (1 : G) • z.2 = z.2
  exact one_smul G z.2

/-- The original infinitesimal generator at the actual identity belongs
to the original native level tangent kernel, for every true source-slice
point. The proof factors through the genuine restricted action coordinates. -/
theorem actualShiftLevelInfinitesimalGenerator_mem_kernel
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (g : G) (hb : actualAngularRadiusSquare q = inner ℝ x x) (u : KSrc)
    (hu : u ∈ actualShiftedSliceWindow A B g) (X : Skew) :
    actualShiftLevelOrbitDerivative A (actualShiftedSliceInclusion A B g u) 1 X ∈
      (actualNativeShiftDifferential A (actualShiftedSliceInclusion A B g u)).ker := by
  let z := actualShiftedSliceInclusion A B g u
  have hD : ((1 : G),u) ∈ actualShiftLevelActionDomain A B B g g := by
    refine ⟨hu,?_⟩
    change actualNativeShiftAction (1 : G) z ∈ (actualNativeShiftedZeroChart A B g).source
    rw [nativeShiftAction_one]
    exact actualShiftedSliceInclusion_source A B g u hu
  let v := actualShiftLevelLocalAction A B B g g ((1 : G),u)
  have hC := actualShiftLevelLocalAction_lands_and_intertwines A B B g g hb hb ((1 : G),u) hD
  have hZ : actualShiftedSliceInclusion A B g v = z := hC.2.trans (nativeShiftAction_one z)
  have hK := actualShiftedSliceDerivative_range_eq_kernel A B g hb v hC.1
  rw [hZ] at hK
  change actualShiftLevelOrbitDerivative A z 1 X ∈ (actualNativeShiftDifferential A z).ker
  rw [← hK]
  refine ⟨actualShiftLevelLocalOrbitDerivative A B B g g (1 : G) u X,?_⟩
  have h := actualShiftLevelOrbitDerivative_factor A B B g g (1 : G) hb hb u hD
  exact (congrArg (fun L : Skew →L[ℝ] TShift => L X) h).symm

#print axioms actualShiftLevelOrbitDerivative_factor
#print axioms actualShiftLevelInfinitesimalGenerator_mem_kernel

end CannasHarness.Chapter24ActualSO3NativeShiftLevelAction
