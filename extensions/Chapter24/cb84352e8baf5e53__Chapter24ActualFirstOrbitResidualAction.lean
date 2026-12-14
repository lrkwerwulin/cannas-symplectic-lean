import CannasHarness.Chapter24ActualFirstLevelOrbitChart

/-! The residual quotient-group action belongs to the literal
first-window orbit quotient already constructed from the genuine
subgroup action. It is not the older full-level orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstOrbitResidualAction

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelNormal
open Ch24ActualFirstLevelOrbitChart Ch24ActualOrbitPatchProjection Ch24NativeNormalResidualDual
open Ch22OrbitStabilizer Ch30ActualSliceLevelAtlas

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [N.Normal] [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H)

local notation "hi" => e.smoothInclusion
local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "α" => actualFirstLevelFullSmoothAction ψ w μ hm N e
local notation "β" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "Q" => NativeFirstLevelOrbitQuotient ψ w μ hm N hi
local notation "q" => actualFirstLevelOrbitProjection ψ w μ hm N hi

/-- Normal conjugation preserves the actual original fiber relation
on the same restricted first level. -/
theorem actual_firstOrbit_fullAction_preserves_relation (g : G) (x y : L)
    (h : q x = q y) :
    letI := A
    q ((α).action g x) = q ((α).action g y) := by
  letI := A
  obtain ⟨n,hn⟩ := (nativeActionOrbitProjection_eq_iff β x y).mp h
  let n' : N := ⟨g*n.val*g⁻¹,Subgroup.Normal.conj_mem ‹N.Normal› n.val n.property g⟩
  have h₀ : (α).action n.val y = x :=
    (actual_firstLevel_full_restrict_subgroup ψ w μ hm N e n y).trans hn
  have ht : (β).action n' ((α).action g y) = (α).action g x := by
    rw [← actual_firstLevel_full_restrict_subgroup ψ w μ hm N e n']
    change (α).action (g*n.val*g⁻¹) ((α).action g y) = (α).action g x
    rw [← (α).mul,mul_assoc (g*n.val),inv_mul_cancel,mul_one,(α).mul,h₀]
  exact (nativeActionOrbitProjection_eq_iff β _ _).mpr ⟨n',ht⟩

private def nativeFirstWindowAmbientOnOrbit (g : G) : Q → Q := by
  letI := A
  letI : MulAction N L := asMulAction β
  exact Quotient.lift (fun x : L ↦ q ((α).action g x))
    (fun x y h ↦ actual_firstOrbit_fullAction_preserves_relation ψ w μ hm N e g x y (Quotient.sound h))

/-- Actual G-action on the originally constructed literal quotient. -/
@[reducible]
def actualFirstWindowAmbientOrbitAction : MulAction G Q where
  smul := nativeFirstWindowAmbientOnOrbit ψ w μ hm N e
  one_smul y := by
    letI := A
    obtain ⟨x,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
    exact congrArg q ((α).one x)
  mul_smul g k y := by
    letI := A
    obtain ⟨x,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
    exact congrArg q ((α).mul g k x)

private def actualFirstWindowAmbientOrbitEnd : G →* Function.End Q :=
  letI : MulAction G Q := actualFirstWindowAmbientOrbitAction ψ w μ hm N e
  MulAction.toEndHom

private theorem actualFirstWindowAmbientOrbitAction_N_trivial :
    N ≤ (actualFirstWindowAmbientOrbitEnd ψ w μ hm N e).ker := by
  letI := A
  intro g hg
  apply MonoidHom.mem_ker.mpr
  funext y
  obtain ⟨x,rfl⟩ := (actual_firstLevel_orbitProjection_openQuotient ψ w μ hm N hi).surjective y
  change q ((α).action g x) = q x
  let n : N := ⟨g,hg⟩
  have ht : (α).action g x = (β).action n x :=
    actual_firstLevel_full_restrict_subgroup ψ w μ hm N e n x
  exact (nativeActionOrbitProjection_eq_iff β _ x).mpr ⟨n,ht.symm⟩

/-- Descend along the actual quotient homomorphism, without changing
or transporting the original orbit carrier. -/
@[reducible]
def actualFirstWindowResidualOrbitAction : MulAction (G ⧸ N) Q :=
  MulAction.ofEndHom
    (QuotientGroup.lift N (actualFirstWindowAmbientOrbitEnd ψ w μ hm N e)
      (actualFirstWindowAmbientOrbitAction_N_trivial ψ w μ hm N e))

theorem actual_firstWindowResidualOrbitAction_mk (g : G) (x : L) :
    letI := A
    letI : MulAction (G ⧸ N) Q := actualFirstWindowResidualOrbitAction ψ w μ hm N e
    (QuotientGroup.mk g : G ⧸ N) • q x = q ((α).action g x) := rfl

#print axioms actual_firstOrbit_fullAction_preserves_relation
#print axioms actualFirstWindowResidualOrbitAction
#print axioms actual_firstWindowResidualOrbitAction_mk
end CannasHarness.Smooth.Ch24ActualFirstOrbitResidualAction
