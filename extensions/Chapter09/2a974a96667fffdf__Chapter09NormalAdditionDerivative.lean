import CannasHarness.Chapter09NormalCotangentComplete
import CannasHarness.Chapter09NativeProductDerivative
import CannasHarness.Chapter09CompactNativeLocalAddition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalAdditionDerivative
open Ch09NativeNormalFiber Ch09NormalBundleMaps Ch09NormalLiftCharts Ch09NormalCotangentComplete
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "V" => StrongDual ℝ F
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "IP" => ModelWithCorners.prod IF IV

def tangentNormal (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (z : CotangentBundle F N) : TangentBundle IE M :=
  (ambientLift S g w hLag z).2

def addition (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (A : TangentBundle IE M→M) : CotangentBundle F N→M :=
  A ∘ tangentNormal S g w hLag

def cotangentTriv (p : N) : PartialDiffeomorph IC IP (CotangentBundle F N) (N×V) ∞ where
  toPartialEquiv := (trivializationAt V (CotangentFiber F N) p).toPartialEquiv
  open_source := (trivializationAt V (CotangentFiber F N) p).open_source
  open_target := (trivializationAt V (CotangentFiber F N) p).open_target
  contMDiffOn_toFun := by
    rw [modelWithCornersSelf_prod]
    exact (trivializationAt V (CotangentFiber F N) p).contMDiffOn
  contMDiffOn_invFun := by
    rw [modelWithCornersSelf_prod]
    exact (trivializationAt V (CotangentFiber F N) p).contMDiffOn_symm

def fiberEquiv (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) :
    V≃L[ℝ]orthogonalNormalFiber S g p := by
  letI : FiniteDimensional ℝ (CotangentFiber F N p) := by
    change FiniteDimensional ℝ (F→L[ℝ]ℝ)
    infer_instance
  exact ((trivializationAt V (CotangentFiber F N) p).continuousLinearEquivAt ℝ p
    (FiberBundle.mem_baseSet_trivializationAt' p)).symm.trans
      (normalCotangent S g w hLag p).symm.toContinuousLinearEquiv

def fiberLift (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) : V→L[ℝ]E :=
  (orthogonalNormalFiber S g p).subtypeL.comp (fiberEquiv S g w hLag p).toContinuousLinearMap

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem normal_complement (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) : IsCompl (tangentImage S p) (orthogonalNormalFiber S g p) := by
  rw [normal_eq_orthogonal]
  exact Ch09NormalLinear.metric_complement
    (show LinearMap.BilinForm ℝ E from (g.metric (S.inclusion p)).bilinear)
    ⟨(g.metric (S.inclusion p)).symmetric⟩ (g.metric (S.inclusion p)).positive (tangentImage S p)

/-- The true base-plus-normal derivative is a continuous linear equivalence,
using the proved metric complement, not a supplied invertible differential. -/
def splitEquiv (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) :
    (F×V)≃L[ℝ]E :=
  (((tangentEquiv S p).prodCongr (fiberEquiv S g w hLag p).toLinearEquiv).trans
    (Submodule.prodEquivOfIsCompl (tangentImage S p) (orthogonalNormalFiber S g p)
      (normal_complement S g p))).toContinuousLinearEquiv

omit [T2Space M] in
theorem splitEquiv_apply (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) (z : F×V) :
    splitEquiv S g w hLag p z= (show E from mfderiv IF IE S.inclusion p z.1)+fiberLift S g w hLag p z.2 := rfl

omit [T2Space M] in
theorem tangentNormal_zero (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) :
    tangentNormal S g w hLag (⟨p,0⟩ : CotangentBundle F N)=⟨S.inclusion p,0⟩ := by
  change (⟨S.inclusion p,((normalCotangent S g w hLag p).symm (0:CotangentFiber F N p)).1⟩ :
    TangentBundle IE M)=_
  rw [map_zero]
  rfl

omit [T2Space M] in
theorem addition_zero (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (A : TangentBundle IE M→M) (hA0 : ∀ q : M,A ⟨q,0⟩=q) (p : N) :
    addition S g w hLag A (⟨p,0⟩ : CotangentBundle F N)=S.inclusion p := by
  change A (tangentNormal S g w hLag ⟨p,0⟩)=_
  rw [tangentNormal_zero,hA0]

omit [T2Space M] in
theorem tangentNormal_triv_fiber (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S) (p : N) (v : V) :
    tangentNormal S g w hLag ((cotangentTriv (F := F) p).symm (p,v))=
      (⟨S.inclusion p,fiberLift S g w hLag p v⟩ : TangentBundle IE M) := by
  have h := (trivializationAt V (CotangentFiber F N) p).symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ)
    p (FiberBundle.mem_baseSet_trivializationAt' p) v
  change tangentNormal S g w hLag
    ((trivializationAt V (CotangentFiber F N) p).toOpenPartialHomeomorph.symm (p,v))=_
  rw [h]
  rfl

theorem addition_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M))
    (hA : ContMDiffOn (IE).tangent IE ∞ A O) :
    ContMDiffOn IC IE ∞ (addition S g w hLag A) (tangentNormal S g w hLag ⁻¹' O) :=
  hA.comp (tangentLift_smooth S g w hLag).contMDiffOn (fun _ hx=>hx)

theorem addition_domain_open (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (O : Set (TangentBundle IE M)) (hO : IsOpen O) :
    IsOpen (tangentNormal S g w hLag ⁻¹' O) :=
  hO.preimage (tangentLift_smooth S g w hLag).continuous

#print axioms normal_complement
#print axioms splitEquiv_apply
#print axioms tangentNormal_zero
#print axioms addition_zero
#print axioms tangentNormal_triv_fiber
#print axioms addition_smooth
#print axioms addition_domain_open
end CannasHarness.Smooth.Ch09NormalAdditionDerivative
