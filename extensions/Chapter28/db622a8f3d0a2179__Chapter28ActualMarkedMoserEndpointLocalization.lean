import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedMoserEndpointLocalization
open CannasHarness.Smooth

variable {E F M N G Q:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [IsManifold IE ∞ M] [IsManifold IF ∞ N] in
/-- Restrict the actual native comparison to the same physical
open initial domain; its inverse on the resulting open target is
literally the restricted actual inverse. -/
def actualNativePartialRestrict (C:PartialDiffeomorph IE IF M N ∞) (U:Set M) (hU:IsOpen U) :
    PartialDiffeomorph IE IF M N ∞ := by
  let e := C.toOpenPartialHomeomorph.restrOpen U hU
  exact { toPartialEquiv:=e.toPartialEquiv
          open_source:=e.open_source
          open_target:=e.open_target
          contMDiffOn_toFun:=C.contMDiffOn_toFun.mono inter_subset_left
          contMDiffOn_invFun:=C.contMDiffOn_invFun.mono inter_subset_left }

omit [IsManifold IE ∞ M] in
/-- Literal pullback along the identity on the original manifold. -/
theorem actualNativePullback_id (k:ℕ) (A:Form E M k) (p:M) :
    Form.pullback (@id M) A p=A p := by
  change (A p).compContinuousLinearMap (mfderiv IE IE (@id M) p)=A p
  rw [mfderiv_id]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

omit [IsManifold IE ∞ M] [IsManifold IF ∞ N] in
/-- The genuine time-one comparison is a partial diffeomorphism
whose source is the common physical open initial domain. Its full
native tensor, equivariance, original center, and moment identities
hold on that domain. -/
theorem exists_actualMarkedMoserEndpoint
    (C:PartialDiffeomorph IE IF M N ∞) (θ:M≃ₘ^∞⟮IE,IE⟯ M)
    (A:Form E M 2) (B:Form F N 2) (U Z:Set M) (hU:IsOpen U) (hZ:Z⊆U)
    (hC:∀p∈U,θ p∈C.source) (hZC:∀p∈Z,θ p=p)
    (ψ:G→M→M) (φ:G→N→N) (μ:M→Q) (ν:N→Q) (hUI:∀g:G,∀p∈U,ψ g p∈U)
    (hEq:∀g:G,∀p∈U,C (θ (ψ g p))=φ g (C (θ p)))
    (hM:∀p∈U,ν (C (θ p))=μ p)
    (hΩ:∀p∈U,Form.pullback (E:=E) (F:=E) (θ:M→M) (Form.pullback (E:=E) (F:=F) (C:M→N) B) p=A p) :
    ∃D:PartialDiffeomorph IE IF M N ∞,D.source=U ∧ Z⊆D.source ∧
      (∀p∈Z,D p=C p) ∧ (∀g:G,∀p∈D.source,ψ g p∈D.source ∧ D (ψ g p)=φ g (D p)) ∧
      (∀g:G,∀q∈D.target,φ g q∈D.target) ∧
      (∀p∈D.source,ν (D p)=μ p) ∧
      ∀p∈D.source,Form.pullback (E:=E) (F:=F) (D:M→N) B p=A p := by
  let S := θ.toPartialDiffeomorph.trans C
  let D := actualNativePartialRestrict S U hU
  have hSrc : D.source=U := by
    change (Set.univ ∩ (θ:M→M) ⁻¹' C.source)∩U=U
    exact Subset.antisymm inter_subset_right (fun p hp↦⟨⟨mem_univ _,hC p hp⟩,hp⟩)
  have hAt (p:M) : D p=C (θ p) := rfl
  refine ⟨D,hSrc,hSrc.symm ▸ hZ,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [hAt,hZC p hp]
  · intro g p hp
    have hp' : p∈U := hSrc ▸ hp
    exact ⟨hSrc.symm ▸ hUI g p hp',hEq g p hp'⟩
  · intro g q hq
    have hqU : D.symm q∈U := hSrc ▸ D.symm.map_source hq
    have hh := D.map_source (hSrc.symm ▸ hUI g (D.symm q) hqU)
    change C (θ (ψ g (D.symm q)))∈D.target at hh
    rw [hEq g (D.symm q) hqU] at hh
    change φ g (D (D.symm q))∈D.target at hh
    have he : φ g (D (D.symm q))=φ g q := congrArg (φ g) (D.right_inv hq)
    exact (congrArg (fun p:N↦p∈D.target) he).mp hh
  · intro p hp
    exact hM p (hSrc ▸ hp)
  · intro p hp
    have hp' : p∈U := hSrc ▸ hp
    have hdc := C.mdifferentiableAt (by simp) (hC p hp')
    have hdt := θ.contMDiff.mdifferentiable (by simp) p
    have hjet := mfderiv_comp p hdc hdt
    change (B (C (θ p))).compContinuousLinearMap (mfderiv IE IF ((C:M→N) ∘ (θ:M→M)) p)=A p
    rw [hjet]
    exact hΩ p hp'

#print axioms actualNativePullback_id
#print axioms exists_actualMarkedMoserEndpoint
end CannasHarness.Chapter28ActualMarkedMoserEndpointLocalization
