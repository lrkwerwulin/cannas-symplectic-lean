import CannasHarness.Chapter28CompactActionNativeJetRigidity
import CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison

/-! The ACTUAL full compact stabilizer acts faithfully on its true
canonical symplectic slice under original effectiveness and connectedness.
Neither slice faithfulness, finite order, a weight basis, a connected
stabilizer nor its own Lie atlas is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualEffectiveCanonicalSlice
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28OriginalZeroOrbitAmbientComparison
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28CanonicalOrbitModelMoment
open CannasHarness.Chapter28CompactActionNativeJetRigidity
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
local notation "rho" => stabilizerRepresentation ψ p

/-- Literal restriction of the ACTUAL full-H derivative to the ACTUAL W.
The inverse is the actual inverse group action, not a chosen spectral model. -/
def actualCanonicalSliceRepresentation : ↥(ψ.stabilizer p)→*(S.W≃L[ℝ]S.W) where
  toFun h := {
    toLinearEquiv := {
      toFun w := ⟨rho h w.val,S.slice_invariant h w⟩
      invFun w := ⟨rho h⁻¹ w.val,S.slice_invariant h⁻¹ w⟩
      left_inv w := by
        apply Subtype.ext
        change rho h⁻¹ (rho h w.val)=w.val
        rw [map_inv]
        exact (rho h).symm_apply_apply w.val
      right_inv w := by
        apply Subtype.ext
        change rho h (rho h⁻¹ w.val)=w.val
        rw [map_inv]
        exact (rho h).apply_symm_apply w.val
      map_add' x y := Subtype.ext (map_add (rho h) x.val y.val)
      map_smul' r w := Subtype.ext (map_smul (rho h) r w.val) }
    continuous_toFun := ((rho h).continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((rho h⁻¹).continuous.comp continuous_subtype_val).subtype_mk _ }
  map_one' := by
    ext w
    exact DFunLike.congr_fun (map_one rho) w.val
  map_mul' h k := by
    ext w
    exact DFunLike.congr_fun (map_mul rho h k) w.val

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] [T2Space M] in
theorem actualCanonicalSliceRepresentation_actual (h : ↥(ψ.stabilizer p)) (w : S.W) :
    (actualCanonicalSliceRepresentation eta S h w).val=
      mfderiv IE IE (ψ.action h.val) p w.val := rfl

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [T2Space M] in
include hPres in
/-- Identity on the true slice FORCES the entire original tangent
operator to be identity: actual orbit and transverse factors are already
proved pointwise fixed by full H. No faithful tangent premise is assumed. -/
theorem actual_slice_identity_forces_native_identity (h : ↥(ψ.stabilizer p))
    (hW : actualCanonicalSliceRepresentation eta S h=1) :
    mfderiv IE IE (ψ.action h.val) p=ContinuousLinearMap.id ℝ E := by
  let hn := canonicalMomentNondegenerate eta (p := p)
  let c := coordinates S hn
  ext v
  let x := c.symm v
  have hSlice : rho h x.2.val=x.2.val := by
    have hh := DFunLike.congr_fun hW x.2
    exact congrArg Subtype.val hh
  have hPair : (x.1,⟨rho h x.2.val,S.slice_invariant h x.2⟩)=x :=
    Prod.ext rfl (Subtype.ext hSlice)
  have hC := coordinates_actual_H_equivariant S hn (originalFormBilinear eta.form) rfl
    (originalPointPreservation eta hPres) h x
  rw [hPair] at hC
  have hV : coordinates S hn x=v := c.apply_symm_apply v
  change rho h v=v
  exact (congrArg (rho h) hV).symm.trans (hC.trans hV)

omit [FiniteDimensional ℝ D] in
include hPres in
/-- True full-H slice kernel is trivial from actual ORIGINAL effective
compact action on connected M. This includes arbitrary infinite-order
and disconnected-stabilizer elements; no character basis is inserted. -/
theorem actual_effective_slice_kernel_trivial [PreconnectedSpace M]
    (hEff : ∀ g : G,(∀ q : M,ψ.action g q=q)→g=1)
    (h : ↥(ψ.stabilizer p)) (hh : actualCanonicalSliceRepresentation eta S h=1) : h=1 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply Subtype.ext
  exact actual_effective_compact_jet_trivial ψ hEff p h.val h.property
    (actual_slice_identity_forces_native_identity eta hPres S h hh)

omit [FiniteDimensional ℝ D] in
include hPres in
/-- ACTUAL faithful slice representation, not a hypothesis of the
following toric-weight dimension count. -/
theorem actual_effective_sliceRepresentation_injective [PreconnectedSpace M]
    (hEff : ∀ g : G,(∀ q : M,ψ.action g q=q)→g=1) :
    Function.Injective (actualCanonicalSliceRepresentation eta S) :=
  (injective_iff_map_eq_one _).mpr (actual_effective_slice_kernel_trivial eta hPres S hEff)

end CannasHarness.Chapter28ActualEffectiveCanonicalSlice
