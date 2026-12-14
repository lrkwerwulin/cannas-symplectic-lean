import CannasHarness.Chapter24ActualDirectOrbitAtlas
import CannasHarness.Chapter24ActualDirectToResidualZero
import CannasHarness.Chapter24ActualSecondWindowOrbitAtlas

/-! The actual direct and second quotient carriers are related by
the map of the same original representatives, proved well-defined and
bijective using the genuine two lifted actions and their exact fibers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectStagedOrbitBijection
open Ch22OrbitStabilizer Ch24ActualOrbitPatchProjection
open Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction Ch24ActualDirectOrbitAtlas
open Ch24ActualDirectToResidualZero Ch24ActualFirstLevel Ch24ActualOpenLevel Ch24NativeMomentRestriction
open Ch24NativeNormalResidualDual Ch24ActualFirstLevelNormal Ch24ActualFirstLevelSubgroup
open Ch24ActualFirstLevelOrbitChart Ch24ActualFirstOrbitSmoothAtlas
open Ch24ActualFirstWindowResidualSmoothAction
open Ch24ActualSecondWindowLevel Ch24ActualSecondWindowResidualAction Ch24ActualSecondWindowOrbitAtlas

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
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

local notation "P" => NativeDirectZeroLevel μ
local notation "A₀" => actualDirectZeroLevelAtlas ψ w μ hm hFree
local notation "j₀" => (Subtype.val : P → M)
local notation "a" => actualDirectZeroLevelSmoothAction ψ w μ hm hFree
local notation "QD" => NativeDirectOrbitQuotient ψ w μ hm hFree
local notation "qD" => actualDirectOrbitProjection ψ w μ hm hFree
local notation "hi" => e.smoothInclusion
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N
local notation "A₁" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "j₁" => actualOpenLevelInclusion (actualFirstWindowOpen ψ w μ hm)
  (restrictedMoment (C := C) N.subtype μ) 0
local notation "geo" => actual_firstWindowLevel_geometry ψ w μ hm N hi
local notation "α" => actualFirstLevelFullSmoothAction ψ w μ hm N e
local notation "β" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "q₁" => actualFirstLevelOrbitProjection ψ w μ hm N hi
local notation "k" => actualDirectToFirstWindowLevel (C := C) ψ w μ hm N hFree
local notation "Z" => NativeSecondWindowLevel ψ w μ hm N e
local notation "t" => actualDirectToResidualZero ψ w μ hm N e hFree

theorem actual_directToFirstWindowLevel_equivariant (g : G) (p : P) :
    letI := A₀
    letI := A₁
    k ((a).action g p) = (α).action g (k p) := by
  letI := A₀
  letI := A₁
  apply (geo).2.1.injective
  exact (actual_directZeroLevelAction_inclusion ψ w μ hm hFree g p).trans
    (actual_firstLevel_full_action_ambient ψ w μ hm N e g (k p)).symm

variable (hN : IsClosed (N : Set G)) (hψ : ψ.IsSymplectic w)
local notation "AQ" => actualFirstOrbitChartedSpace ψ w μ hm N hi hN
local notation "A₂" => actualSecondWindowLevelAtlas ψ w μ hm N e hN hψ
local notation "δ" => actualSecondWindowResidualSmoothAction ψ w μ hm N e hN hψ
local notation "Q₂" => NativeSecondWindowOrbitQuotient ψ w μ hm N e hN hψ
local notation "q₂" => actualSecondWindowOrbitProjection ψ w μ hm N e hN hψ

theorem actual_directToResidualZero_equivariant (g : G) (p : P) :
    letI := A₀
    letI := A₂
    t ((a).action g p) = (δ).action (QuotientGroup.mk g) (t p) := by
  letI := A₀
  letI := A₁
  letI := AQ
  letI := A₂
  apply Subtype.ext
  change q₁ (k ((a).action g p)) =
    (actualFirstWindowResidualSmoothAction ψ w μ hm N e hN).action
      (QuotientGroup.mk g) (q₁ (k p))
  rw [actual_directToFirstWindowLevel_equivariant ψ w μ hm N e hFree]
  exact (actual_firstWindowResidualSmoothAction_mk ψ w μ hm N e hN g (k p)).symm

/-- Equality in the actual residual zero subtype is exactly the orbit
relation for the original subgroup action on the original G zero level. -/
theorem actual_directToResidualZero_eq_iff (x y : P) :
    letI := A₀
    t x = t y ↔ ∃ n : N, (a).action n.val y = x := by
  letI := A₀
  letI := A₁
  constructor
  · intro hx
    have hh : q₁ (k x) = q₁ (k y) := congrArg Subtype.val hx
    obtain ⟨n, hn⟩ := (nativeActionOrbitProjection_eq_iff β (k x) (k y)).mp hh
    refine ⟨n,?_⟩
    apply (actual_directToFirstWindowLevel_embedding (C := C) ψ w μ hm N hFree).injective
    rw [actual_directToFirstWindowLevel_equivariant ψ w μ hm N e hFree,
      actual_firstLevel_full_restrict_subgroup ψ w μ hm N e n (k y)]
    exact hn
  · rintro ⟨n,rfl⟩
    apply Subtype.ext
    change q₁ (k ((a).action n.val y)) = q₁ (k y)
    apply (nativeActionOrbitProjection_eq_iff β _ _).mpr
    refine ⟨n,?_⟩
    rw [actual_directToFirstWindowLevel_equivariant ψ w μ hm N e hFree,
      actual_firstLevel_full_restrict_subgroup ψ w μ hm N e n (k y)]

/-- The actual composite through the residual zero layer identifies
precisely the original G orbits. -/
theorem actual_directToSecondOrbit_eq_iff (x y : P) :
    letI := A₀
    q₂ (t x) = q₂ (t y) ↔ ∃ g : G, (a).action g y = x := by
  letI := A₀
  letI := A₂
  rw [show q₂ (t x) = q₂ (t y) ↔ ∃ z : G ⧸ N, (δ).action z (t y) = t x
    from nativeActionOrbitProjection_eq_iff δ (t x) (t y)]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
    have h : t x = t ((a).action g y) := hz.symm.trans
      (actual_directToResidualZero_equivariant ψ w μ hm N e hFree hN hψ g y).symm
    obtain ⟨n,hn⟩ := (actual_directToResidualZero_eq_iff ψ w μ hm N e hFree
      x ((a).action g y)).mp h
    exact ⟨n.val * g, ((a).mul n.val g y).trans hn⟩
  · rintro ⟨g,rfl⟩
    exact ⟨QuotientGroup.mk g,
      (actual_directToResidualZero_equivariant ψ w μ hm N e hFree hN hψ g y).symm⟩

/-- Literal descent of q₂ ∘ t on the actual direct orbit quotient. -/
def actualDirectStagedOrbitMap : QD → Q₂ := by
  letI := A₀
  letI : MulAction G P := asMulAction a
  exact Quotient.lift (q₂ ∘ t) (fun x y h ↦
    (actual_directToSecondOrbit_eq_iff ψ w μ hm N e hFree hN hψ x y).mpr h)

local notation "f" => actualDirectStagedOrbitMap ψ w μ hm N e hFree hN hψ

theorem actual_directStagedOrbitMap_projection : f ∘ qD = q₂ ∘ t := rfl

theorem actual_directStagedOrbitMap_bijective : Bijective f := by
  letI := A₀
  have hD := (actual_directOrbitProjection_openQuotient ψ w μ hm hFree).surjective
  have h₂ := (actual_secondWindowOrbitProjection_openQuotient ψ w μ hm N e hN hψ).surjective
  have ht := actual_directToResidualZero_surjective ψ w μ hm N e hFree
  constructor
  · intro x y hh
    obtain ⟨p,rfl⟩ := hD x
    obtain ⟨r,rfl⟩ := hD y
    exact (actual_directOrbitProjection_eq_iff ψ w μ hm hFree p r).mpr
      ((actual_directToSecondOrbit_eq_iff ψ w μ hm N e hFree hN hψ p r).mp hh)
  · intro x
    obtain ⟨z,rfl⟩ := h₂ x
    obtain ⟨p,rfl⟩ := ht z
    exact ⟨qD p,rfl⟩

#print axioms actual_directToFirstWindowLevel_equivariant
#print axioms actual_directToResidualZero_equivariant
#print axioms actual_directToResidualZero_eq_iff
#print axioms actual_directToSecondOrbit_eq_iff
#print axioms actualDirectStagedOrbitMap
#print axioms actual_directStagedOrbitMap_projection
#print axioms actual_directStagedOrbitMap_bijective
end CannasHarness.Smooth.Ch24ActualDirectStagedOrbitBijection

