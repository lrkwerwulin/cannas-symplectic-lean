import CannasHarness.Chapter28NativeContinuousAnnihilatorTransport
import CannasHarness.Chapter28ActualStabilizerTransverseSlice

/-! Literal full-H-equivariant transport ann(K)×W to the SAME canonical
normal W+T, via actual transverse momentum and addition in original E.
No arbitrary metric normal or equal-dimension model is substituted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeContinuousAnnihilatorTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {p : M}
  {B : LinearMap.BilinForm ℝ E} (S : ActualCanonicalOrbitFiber ψ p B)
local notation "L" => LinearMap.range (ContinuousLinearMap.toLinearMap (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1))
local notation "NS" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- The SAME canonical W+T is complementary to the actual original
orbit image, not merely an arbitrary normal of the right dimension. -/
theorem canonical_normal_complement : IsCompl L NS :=
  (S.orbit_disjoint_slice).isCompl_sup_right_of_isCompl_sup_left
    (by rw [S.orbit_sup_slice];exact S.transverse_complement.symm)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- Actual transverse T and slice W have zero intersection. -/
theorem canonical_transverse_slice_disjoint : Disjoint S.T S.W := by
  have hW : S.W ≤ B.orthogonal L := by rw [← S.orbit_sup_slice];exact le_sup_right
  exact S.transverse_complement.disjoint.mono_right hW

/-- Exact original tangent addition, with the literal normal W+T. -/
def canonicalNormalSum : (S.T×S.W) →ₗ[ℝ] N where
  toFun x := ⟨x.1.val+x.2.val,Submodule.mem_sup.mpr
    ⟨x.2.val,x.2.property,x.1.val,x.1.property,add_comm _ _⟩⟩
  map_add' x y := by apply Subtype.ext;change (x.1.val+y.1.val)+(x.2.val+y.2.val) =
      (x.1.val+x.2.val)+(y.1.val+y.2.val);abel
  map_smul' r x := by apply Subtype.ext;change r • x.1.val+r • x.2.val = r • (x.1.val+x.2.val);rw [smul_add]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- Actual sum is bijective onto W+T, with uniqueness from the derived
intersection zero; no bijective matching witness is supplied. -/
theorem canonicalNormalSum_bijective : Function.Bijective (canonicalNormalSum S) := by
  constructor
  · intro x y h
    have hv := congrArg Subtype.val h
    change x.1.val+x.2.val=y.1.val+y.2.val at hv
    have he : x.1.val-y.1.val = y.2.val-x.2.val := by
      calc
        x.1.val-y.1.val = (x.1.val+x.2.val)-(y.1.val+x.2.val) := by abel
        _ = (y.1.val+y.2.val)-(y.1.val+x.2.val) := congrArg (fun v : E ↦ v-(y.1.val+x.2.val)) hv
        _ = y.2.val-x.2.val := by abel
    have hT : x.1.val-y.1.val ∈ S.T := S.T.sub_mem x.1.property y.1.property
    have hW : x.1.val-y.1.val ∈ S.W := he.symm ▸ S.W.sub_mem y.2.property x.2.property
    have hz := (Submodule.disjoint_def.mp (canonical_transverse_slice_disjoint S)) _ hT hW
    have h1 : x.1 = y.1 := Subtype.ext (sub_eq_zero.mp hz)
    have h2 : x.2 = y.2 := by
      apply Subtype.ext
      rw [congrArg Subtype.val h1] at hv
      exact add_left_cancel hv
    exact Prod.ext h1 h2
  · intro n
    obtain ⟨w,hw,t,ht,he⟩ := Submodule.mem_sup.mp n.property
    refine ⟨(⟨t,ht⟩,⟨w,hw⟩),?_⟩
    apply Subtype.ext
    change t+w=n.val
    exact (add_comm t w).trans he

/-- Constructed algebraic normal sum coordinates. -/
def canonicalNormalSumEquiv : (S.T×S.W) ≃ₗ[ℝ] N :=
  LinearEquiv.ofBijective (canonicalNormalSum S) (canonicalNormalSum_bijective S)

/-- Actual native continuous fiber transport from literal ann(K)×W
into the SAME canonical normal, via the original signed momentum. -/
def canonicalNormalFiberEquiv (hn : B.Nondegenerate) : (AnnK×S.W) ≃L[ℝ] N := by
  let e : (AnnK×S.W) ≃ₗ[ℝ] (S.T×S.W) :=
    (canonicalContinuousMomentum S hn).symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ S.W)
  let f := e.trans (canonicalNormalSumEquiv S)
  have h := LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := AnnK×S.W) (F := N) f
  exact h

/-- The transport is literal transverse inverse momentum PLUS w in E. -/
theorem canonicalNormalFiberEquiv_apply (hn : B.Nondegenerate) (ell : AnnK) (w : S.W) :
    (canonicalNormalFiberEquiv S hn (ell,w)).val =
      ((canonicalContinuousMomentum S hn).symm ell).val + w.val := rfl

/-- Full ACTUAL H equivariance: native isotropy unchanged on W, actual
transverse coordinate fixed, including disconnected H components. -/
theorem canonicalNormalFiberEquiv_full_H (hn : B.Nondegenerate)
    (h : ↥(ψ.stabilizer p)) (ell : AnnK) (w : S.W) :
    (canonicalNormalFiberEquiv S hn
      (ell,⟨stabilizerRepresentation ψ p h w.val,S.slice_invariant h w⟩)).val =
      stabilizerRepresentation ψ p h (canonicalNormalFiberEquiv S hn (ell,w)).val := by
  rw [canonicalNormalFiberEquiv_apply,canonicalNormalFiberEquiv_apply,map_add,
    S.transverse_fixed h ((canonicalContinuousMomentum S hn).symm ell)]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
/-- The exact canonical normal is invariant under every actual H
operator; it is not an invariant metric normal supplied externally. -/
theorem canonical_normal_full_H (h : ↥(ψ.stabilizer p)) (v : E) (hv : v ∈ NS) :
    stabilizerRepresentation ψ p h v ∈ NS := by
  obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
  have hf := S.transverse_fixed h ⟨t,ht⟩
  rw [map_add,hf]
  exact Submodule.mem_sup.mpr ⟨stabilizerRepresentation ψ p h w,S.slice_invariant h ⟨w,hw⟩,t,ht,rfl⟩

end CannasHarness.Chapter28CanonicalNormalFiberTransport
