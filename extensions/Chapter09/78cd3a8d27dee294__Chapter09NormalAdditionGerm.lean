import CannasHarness.Chapter09NormalAdditionDerivative
import CannasHarness.Chapter09NativeInverseCriterion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalAdditionGerm
open Ch09NormalAdditionDerivative Ch09NormalLiftCharts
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

omit [FiniteDimensional ℝ F] in
theorem triv_symm_zero (p : N) :
    (cotangentTriv (F := F) p).symm (p,0)=(⟨p,0⟩ : CotangentBundle F N) := by
  have h := (trivializationAt V (CotangentFiber F N) p).symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ)
    p (FiberBundle.mem_baseSet_trivializationAt' p) (0:V)
  change (trivializationAt V (CotangentFiber F N) p).toOpenPartialHomeomorph.symm (p,0)=_
  rw [h,map_zero]

/-- The normal restriction of an actual local addition has the actual
base-plus-normal joint derivative in native local bundle coordinates. -/
theorem joint_derivative (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O)
    (hA0 : ∀ q : M,A ⟨q,0⟩=q) (p : N)
    (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    HasMFDerivAt IP IE
      (addition S g w hLag A ∘ (cotangentTriv (F := F) p).symm) (p,0)
      (splitEquiv S g w hLag p).toContinuousLinearMap := by
  let t := cotangentTriv (F := F) p
  let f := addition S g w hLag A
  let P := tangentNormal S g w hLag ⁻¹' O
  let G := f ∘ t.symm
  have hP : IsOpen P := addition_domain_open S g w hLag O hO
  have hf : ContMDiffOn IC IE ∞ f P := addition_smooth S g w hLag A O hA
  have hzP : (⟨p,0⟩ : CotangentBundle F N)∈P := by
    change tangentNormal S g w hLag ⟨p,0⟩∈O
    rw [tangentNormal_zero]
    exact hz _
  have htarget : (p,(0:V))∈t.target :=
    (trivializationAt V (CotangentFiber F N) p).mem_target.mpr
      (FiberBundle.mem_baseSet_trivializationAt' p)
  have ht : ContMDiffAt IP IC ∞ t.symm (p,0) :=
    t.contMDiffOn_invFun.contMDiffAt (t.open_target.mem_nhds htarget)
  have hf0 : ContMDiffAt IC IE ∞ f (t.symm (p,0)) := by
    rw [triv_symm_zero]
    exact hf.contMDiffAt (hP.mem_nhds hzP)
  have hG : MDifferentiableAt IP IE G (p,0) :=
    (hf0.comp (p,0) ht).mdifferentiableAt (by simp)
  have hbase : HasMFDerivAt IF IE (fun q : N=>G (q,0)) p
      (show F→L[ℝ]E from mfderiv IF IE S.inclusion p) := by
    apply S.closedEmbedding.1.1.mdifferentiableAt (by simp) |>.hasMFDerivAt |>.congr_of_eventuallyEq
    have hn : ∀ᶠ q : N in 𝓝 p,q∈(trivializationAt V (CotangentFiber F N) p).baseSet :=
      (trivializationAt V (CotangentFiber F N) p).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' p)
    filter_upwards [hn] with q hq
    have he := (trivializationAt V (CotangentFiber F N) p).symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ)
      q hq (0:V)
    change f ((trivializationAt V (CotangentFiber F N) p).toOpenPartialHomeomorph.symm (q,0))=S.inclusion q
    rw [he,map_zero]
    exact addition_zero S g w hLag A hA0 q
  have hfiber : HasMFDerivAt IV IE (fun v : V=>G (p,v)) 0 (show V→L[ℝ]E from fiberLift S g w hLag p) := by
    let B : V→L[ℝ]E := fiberLift S g w hLag p
    have hB : HasMFDerivAt IV IE B 0 B := B.hasFDerivAt.hasMFDerivAt
    have hout : HasMFDerivAt IE IE (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) (B 0) (ContinuousLinearMap.id ℝ E) := by
      rw [B.map_zero]
      exact hvert
    have hh := hout.comp (0:V) hB
    have he : (fun v : V=>G (p,v))=
        (fun v : V=>A (⟨S.inclusion p,fiberLift S g w hLag p v⟩ : TangentBundle IE M)) := by
      funext v
      change A (tangentNormal S g w hLag (t.symm (p,v)))=_
      rw [tangentNormal_triv_fiber]
    rw [he]
    apply hh.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have h := Ch09NativeProductDerivative.hasMFDerivAt_of_slices G p (0:V) hG
    (mfderiv IF IE S.inclusion p) (fiberLift S g w hLag p) hbase hfiber
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro z
  exact (splitEquiv_apply S g w hLag p z).symm

/-- Invertibility of the ACTUAL total derivative of the normal-restricted
addition is derived using the actual smooth bundle trivialization. -/
theorem exists_invertible_derivative (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O)
    (hA0 : ∀ q : M,A ⟨q,0⟩=q) (p : N)
    (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    ∃ L : CotangentModel F≃L[ℝ]E,HasMFDerivAt IC IE (addition S g w hLag A) ⟨p,0⟩ L.toContinuousLinearMap := by
  let t := cotangentTriv (F := F) p
  let f := addition S g w hLag A
  have htarget : (p,(0:V))∈t.target :=
    (trivializationAt V (CotangentFiber F N) p).mem_target.mpr
      (FiberBundle.mem_baseSet_trivializationAt' p)
  have ht : IsLocalDiffeomorphAt IP IC ∞ t.symm (p,0) :=
    PartialDiffeomorph.isLocalDiffeomorphAt IP IC ∞ t.symm htarget
  let T := ht.mfderivToContinuousLinearEquiv (by simp)
  let L := T.symm.trans (splitEquiv S g w hLag p)
  have hp : (⟨p,0⟩ : CotangentBundle F N)∈tangentNormal S g w hLag ⁻¹' O := by
    change tangentNormal S g w hLag ⟨p,0⟩∈O
    rw [tangentNormal_zero]
    exact hz _
  have hf : MDifferentiableAt IC IE f ⟨p,0⟩ :=
    ((addition_smooth S g w hLag A O hA).contMDiffAt
      ((addition_domain_open S g w hLag O hO).mem_nhds hp)).mdifferentiableAt (by simp)
  have hDf : HasMFDerivAt IC IE f (t.symm (p,0)) (mfderiv IC IE f ⟨p,0⟩) := by
    rw [triv_symm_zero]
    exact hf.hasMFDerivAt
  have hcomp := hDf.comp (p,0) (ht.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcmp := hasMFDerivAt_unique hcomp
    (joint_derivative S g w hLag A O hO hA hz hA0 p hvert)
  have he : (mfderiv IC IE f ⟨p,0⟩ : CotangentModel F→L[ℝ]E)=L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    have heq := congrArg (fun D : (F×V)→L[ℝ]E=>D (T.symm u)) hcmp
    change mfderiv IC IE f ⟨p,0⟩ (T (T.symm u))=splitEquiv S g w hLag p (T.symm u) at heq
    rw [T.apply_symm_apply] at heq
    exact heq
  exact ⟨L,hf.hasMFDerivAt.congr_mfderiv he⟩

/-- An actual native local diffeomorphism germ along the normal zero
section, obtained by the real inverse function theorem. -/
theorem isLocalDiffeomorphAt_zero (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w : SymplecticForm E M) (hLag : IsLagrangianSubmanifold w S)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O)
    (hA0 : ∀ q : M,A ⟨q,0⟩=q) (p : N)
    (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    IsLocalDiffeomorphAt IC IE ∞ (addition S g w hLag A) (⟨p,0⟩ : CotangentBundle F N) := by
  letI := cotangent_manifold (F := F) (N := N)
  obtain ⟨L,hL⟩ := exists_invertible_derivative S g w hLag A O hO hA hz hA0 p hvert
  apply Ch09NativeInverseCriterion.isLocalDiffeomorphAt_of_hasMFDerivAt
    (addition_domain_open S g w hLag O hO) (addition S g w hLag A)
    (addition_smooth S g w hLag A O hA) ⟨p,0⟩ _ L hL
  change tangentNormal S g w hLag ⟨p,0⟩∈O
  rw [tangentNormal_zero]
  exact hz _

#print axioms triv_symm_zero
#print axioms joint_derivative
#print axioms exists_invertible_derivative
#print axioms isLocalDiffeomorphAt_zero
end CannasHarness.Smooth.Ch09NormalAdditionGerm
