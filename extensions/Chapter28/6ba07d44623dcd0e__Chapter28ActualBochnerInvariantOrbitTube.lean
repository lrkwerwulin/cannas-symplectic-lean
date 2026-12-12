import CannasHarness.Chapter28ActualBochnerParameterAction
import CannasHarness.Chapter28ActualOpenInjectiveLocalDiffeomorph
import CannasHarness.NativeInvariantNeighborhood
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualBochnerInvariantOrbitTube
open CannasHarness.Smooth
open CannasHarness.NativeInvariantNeighborhood
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
open CannasHarness.Chapter28ActualBochnerParameterAction
open CannasHarness.Chapter28ActualOpenInjectiveLocalDiffeomorph

variable {D B E G L M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G]
  [Group L] [TopologicalSpace L] [ChartedSpace B L]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (a : SmoothAction B L E M)
  (p : M) (hp : ∀ h : G,ψ.action h p=p)
local notation "IM" => 𝓘(ℝ,E)
variable (W : Submodule ℝ E)(c : OpenPartialHomeomorph M E)(hz : (0:E)∈c.target)
  (hC : ActualBochnerParameterCompatible ψ p hp W c)
local notation "X" => actualBochnerSliceOpen W c
local notation "s" => actualBochnerSliceMap W c
local notation "z" => (⟨(0:W),hz⟩ : X)
local notation "I₀" => (𝓘(ℝ,B).prod 𝓘(ℝ,W))

/-- A true double invariant neighborhood of the entire original orbit.
The same original smooth map gives the compact-product chart,
not a chart recentered orbit by orbit. The original stabilizer acts
by its true derivative on the transverse coordinate, and L by
left multiplication on the compact coordinate. -/
theorem exists_actualBochnerInvariantOrbitTube_restriction
    (hComm : ∀ (h : G) (l : L) (x : M),ψ.action h (a.action l x)=a.action l (ψ.action h x))
    (hCenter : s z=p) (V : Set X)(C : PartialDiffeomorph I₀ IM (L×X) M ∞)
    (hV : IsOpen V) (hzV : z∈V) (hCS : C.source=(univ×ˢV))
    (hCF : ∀ q : L×X,C q=a.action q.1 (s q.2)) :
    letI := actualBochnerParameterMulAction ψ p hp W c hC
    ∃ (A : Set X)(F : PartialDiffeomorph I₀ IM (L×X) M ∞),
      IsOpen A ∧ z∈A ∧
      (∀ g : G,∀ u : X,g•u∈A ↔ u∈A) ∧
      F.source=(univ×ˢA) ∧
      F.target=(fun q : L×X↦a.action q.1 (s q.2)) '' (univ×ˢA) ∧
      (∀ q : L×X,F q=a.action q.1 (s q.2)) ∧
      (∀ (g : G)(l : L)(q : L×X),F (l*q.1,g•q.2)=a.action l (ψ.action g (F q))) ∧
      (∀ (g : G)(l : L),∀ y∈F.target,a.action l (ψ.action g y)∈F.target) ∧
      (∀ l : L,a.action l p∈F.target) := by
  letI := actualBochnerParameterMulAction ψ p hp W c hC
  let A := invariantCore (G:=G) V
  let S : Set (L×X) := univ×ˢA
  let f (q : L×X) := a.action q.1 (s q.2)
  have hA : IsOpen A := isOpen_invariantCore (actualBochnerParameter_joint_continuous ψ p hp W c hC) hV
  have hzA : z∈A := fun g↦(congrArg (fun u : X↦u∈V)
    (actualBochnerParameter_center_fixed ψ p hp W c hC z hCenter g)).mpr hzV
  have hAS : S⊆C.source := by
    intro q hq
    rw [hCS]
    exact ⟨hq.1,invariantCore_subset V hq.2⟩
  have hf : ∀ q : L×X,f q=C q := fun q↦(hCF q).symm
  have hEq : f=(C:L×X→M) := funext hf
  have hLoc : IsLocalDiffeomorphOn I₀ IM ∞ f S := by
    rw [hEq]
    intro q
    exact C.isLocalDiffeomorphAt I₀ IM ∞ (hAS q.property)
  have hInj : InjOn f S := by
    rw [hEq]
    exact C.injOn.mono hAS
  obtain ⟨F,hFs,hFt,hF⟩ := exists_actualPartialDiffeomorph_from_injOn (I:=I₀) (J:=IM) f S
    (isOpen_univ.prod hA) (1,z) hLoc hInj
  have hFun (q : L×X) : F q=f q := congrFun hF q
  have hAeq := smul_mem_invariantCore_iff (G:=G) V
  have hTw (g : G)(l : L)(q : L×X) :
      F (l*q.1,g•q.2)=a.action l (ψ.action g (F q)) := by
    calc
      F (l*q.1,g•q.2)=a.action (l*q.1) (s (g•q.2)) := hFun _
      _=a.action l (a.action q.1 (s (g•q.2))) := a.mul l q.1 _
      _=a.action l (a.action q.1 (ψ.action g (s q.2))) :=
        congrArg (a.action l ∘ a.action q.1)
          (actualBochnerParameter_slice_equivariant ψ p hp W c hC g q.2)
      _=a.action l (ψ.action g (a.action q.1 (s q.2))) :=
        congrArg (a.action l) (hComm g q.1 (s q.2)).symm
      _=a.action l (ψ.action g (F q)) := congrArg (a.action l ∘ ψ.action g) (hFun q).symm
  refine ⟨A,F,hA,hzA,hAeq,hFs,hFt,hFun,hTw,?_,?_⟩
  · intro g l y hy
    have hy' : y∈f '' S := (congrArg (fun T : Set M↦y∈T) hFt).mp hy
    obtain ⟨q,hq,hqy⟩ := hy'
    rw [hFt]
    refine ⟨(l*q.1,g•q.2),⟨mem_univ _,(hAeq g q.2).mpr hq.2⟩,?_⟩
    exact (hFun _).symm.trans ((hTw g l q).trans (congrArg (a.action l ∘ ψ.action g)
      ((hFun q).trans hqy)))
  · intro l
    rw [hFt]
    exact ⟨(l,z),⟨mem_univ _,hzA⟩,congrArg (a.action l) hCenter⟩

end CannasHarness.Chapter28ActualBochnerInvariantOrbitTube
