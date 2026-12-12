import CannasHarness.Chapter09GeneralNormalNative
import CannasHarness.Chapter09NormalAdditionDerivative
import CannasHarness.Chapter09NativeInverseCriterion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GeneralNormalAdditionGerm
open Ch09NativeNormalFiber Ch09GeneralNormalFrames Ch09GeneralNormalTrivialization
open Ch09GeneralNormalAtlas Ch09GeneralNormalNative
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
variable (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
local notation "X" => OrthogonalNormalBundle S g
local instance : ChartedSpace E X := nativeAtlas S g
local instance : IsManifold IE ∞ X := native_manifold S g

def zero (p : N) : X := orthogonalNormalPoint p 0
def tangentNormal (n : X) : TangentBundle IE M := n.1.2
def addition (A : TangentBundle IE M→M) : X→M := A ∘ tangentNormal S g

def fiberLift (p : N) : fixedNormal S g p→L[ℝ]E :=
  (orthogonalNormalFiber S g p).subtypeL.comp
    (fiberEquiv S g p (data S g p) p (data S g p).center).toContinuousLinearMap

def splitEquiv (p : N) : (F×fixedNormal S g p)≃L[ℝ]E :=
  (((tangentEquiv S p).prodCongr
    (fiberEquiv S g p (data S g p) p (data S g p).center).toLinearEquiv).trans
      (Submodule.prodEquivOfIsCompl (tangentImage S p) (orthogonalNormalFiber S g p)
        (Ch09NormalAdditionDerivative.normal_complement S g p))).toContinuousLinearEquiv

omit [T2Space M] in
theorem splitEquiv_apply (p : N) (z : F×fixedNormal S g p) :
    splitEquiv S g p z=(show E from mfderiv IF IE S.inclusion p z.1)+fiberLift S g p z.2 := rfl

theorem inverse_zero (p : N) :
    (nativeTriv S g p).symm (p,0)=zero S g p := by
  change inverse S g p (data S g p) (p,0)=orthogonalNormalPoint p 0
  rw [inverse,dif_pos (data S g p).center,map_zero]

theorem inverse_fiber (p : N) (v : fixedNormal S g p) :
    tangentNormal S g ((nativeTriv S g p).symm (p,v))=
      (⟨S.inclusion p,fiberLift S g p v⟩ : TangentBundle IE M) := by
  change (inverse S g p (data S g p) (p,v)).1.2=_
  rw [inverse,dif_pos (data S g p).center]
  rfl

theorem addition_domain_open (O : Set (TangentBundle IE M)) (hO : IsOpen O) :
    IsOpen (tangentNormal S g ⁻¹' O) :=
  hO.preimage (native_inclusion_smooth S g).snd.continuous

theorem addition_smooth (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M))
    (hA : ContMDiffOn (IE).tangent IE ∞ A O) :
    ContMDiffOn IE IE ∞ (addition S g A) (tangentNormal S g ⁻¹' O) :=
  hA.comp (native_inclusion_smooth S g).snd.contMDiffOn (fun _ h=>h)

theorem joint_derivative (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O) (hA0 : ∀ q : M,A ⟨q,0⟩=q)
    (p : N) (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    HasMFDerivAt ((IF).prod 𝓘(ℝ,fixedNormal S g p)) IE
      (addition S g A ∘ (nativeTriv S g p).symm) (p,0) (splitEquiv S g p).toContinuousLinearMap := by
  let C := fixedNormal S g p
  let t := nativeTriv S g p
  let f := addition S g A
  let G := f ∘ t.symm
  have hP := addition_domain_open S g O hO
  have hzero : zero S g p∈tangentNormal S g ⁻¹' O := hz _
  have hf : ContMDiffAt IE IE ∞ f (t.symm (p,0)) := by
    rw [inverse_zero]
    exact (addition_smooth S g A O hA).contMDiffAt (hP.mem_nhds hzero)
  have htarget : (p,(0:C))∈t.target := ⟨(data S g p).center,mem_univ _⟩
  have ht := t.contMDiffOn_invFun.contMDiffAt (t.open_target.mem_nhds htarget)
  have hG := (hf.comp (p,0) ht).mdifferentiableAt (by simp)
  have hbase : HasMFDerivAt IF IE (fun q : N=>G (q,0)) p
      (show F→L[ℝ]E from mfderiv IF IE S.inclusion p) := by
    apply S.closedEmbedding.1.1.mdifferentiableAt (by simp) |>.hasMFDerivAt |>.congr_of_eventuallyEq
    have hn : ∀ᶠ q : N in 𝓝 p,q∈(data S g p).domain :=
      (data S g p).open_domain.mem_nhds (data S g p).center
    filter_upwards [hn] with q hq
    change A (inverse S g p (data S g p) (q,0)).1.2=S.inclusion q
    rw [inverse,dif_pos hq,map_zero]
    exact hA0 _
  have hfiber : HasMFDerivAt 𝓘(ℝ,C) IE (fun v : C=>G (p,v)) 0
      (show C→L[ℝ]E from fiberLift S g p) := by
    let B : C→L[ℝ]E := fiberLift S g p
    have hB : HasMFDerivAt 𝓘(ℝ,C) IE B 0 B := B.hasFDerivAt.hasMFDerivAt
    have hout : HasMFDerivAt IE IE (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M))
        (B 0) (ContinuousLinearMap.id ℝ E) := by rw [B.map_zero]; exact hvert
    have hh := hout.comp (0:C) hB
    have he : (fun v : C=>G (p,v))=
        (fun v : C=>A (⟨S.inclusion p,fiberLift S g p v⟩ : TangentBundle IE M)) := by
      funext v
      change A (tangentNormal S g (t.symm (p,v)))=_
      rw [inverse_fiber]
    rw [he]
    apply hh.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have h := Ch09NativeProductDerivative.hasMFDerivAt_of_slices G p (0:C) hG
    (mfderiv IF IE S.inclusion p) (fiberLift S g p) hbase hfiber
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro z
  exact (splitEquiv_apply S g p z).symm

theorem exists_invertible_derivative (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O) (hA0 : ∀ q : M,A ⟨q,0⟩=q)
    (p : N) (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    ∃ L : E≃L[ℝ]E,HasMFDerivAt IE IE (addition S g A) (zero S g p) L.toContinuousLinearMap := by
  let C := fixedNormal S g p
  let t := nativeTriv S g p
  let f := addition S g A
  have htarget : (p,(0:C))∈t.target := ⟨(data S g p).center,mem_univ _⟩
  have ht : IsLocalDiffeomorphAt ((IF).prod 𝓘(ℝ,C)) IE ∞ t.symm (p,0) :=
    PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ t.symm htarget
  let T := ht.mfderivToContinuousLinearEquiv (by simp)
  let L := T.symm.trans (splitEquiv S g p)
  have hf : MDifferentiableAt IE IE f (zero S g p) :=
    ((addition_smooth S g A O hA).contMDiffAt
      ((addition_domain_open S g O hO).mem_nhds (hz (S.inclusion p)))).mdifferentiableAt (by simp)
  have hDf : HasMFDerivAt IE IE f (t.symm (p,0)) (mfderiv IE IE f (zero S g p)) := by
    rw [inverse_zero]
    exact hf.hasMFDerivAt
  have hcomp := hDf.comp (p,0) (ht.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcmp := hasMFDerivAt_unique hcomp (joint_derivative S g A O hO hA hz hA0 p hvert)
  have he : (mfderiv IE IE f (zero S g p) : E→L[ℝ]E)=L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    have heq := congrArg (fun D : (F×C)→L[ℝ]E=>D (T.symm u)) hcmp
    change mfderiv IE IE f (zero S g p) (T (T.symm u))=splitEquiv S g p (T.symm u) at heq
    rw [T.apply_symm_apply] at heq
    exact heq
  exact ⟨L,hf.hasMFDerivAt.congr_mfderiv he⟩

/-- Genuine native local tube germ in arbitrary codimension, using only
an actual local addition; the compact endpoint constructs that addition. -/
theorem isLocalDiffeomorphAt_zero (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O) (hA0 : ∀ q : M,A ⟨q,0⟩=q)
    (p : N) (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    IsLocalDiffeomorphAt IE IE ∞ (addition S g A) (zero S g p) := by
  obtain ⟨L,hL⟩ := exists_invertible_derivative S g A O hO hA hz hA0 p hvert
  exact Ch09NativeInverseCriterion.isLocalDiffeomorphAt_of_hasMFDerivAt
    (addition_domain_open S g O hO) (addition S g A) (addition_smooth S g A O hA)
      (zero S g p) (hz _) L hL

#print axioms splitEquiv_apply
#print axioms inverse_zero
#print axioms inverse_fiber
#print axioms addition_domain_open
#print axioms addition_smooth
#print axioms joint_derivative
#print axioms exists_invertible_derivative
#print axioms isLocalDiffeomorphAt_zero
end CannasHarness.Smooth.Ch09GeneralNormalAdditionGerm
